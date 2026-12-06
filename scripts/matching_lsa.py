"""Corpus-fitted latent semantic retrieval. Reads descriptors on stdin and emits JSON."""
import json
import sys

try:
    import numpy as np
    import sklearn
    from sklearn.decomposition import TruncatedSVD
    from sklearn.feature_extraction.text import TfidfVectorizer
    from sklearn.preprocessing import normalize
except ImportError:
    sys.exit("Install scikit-learn in your local Python environment for --rank lsa.")


def identity(tokens):
    return tokens


def rank(data):
    docs, queries = data["documents"], data["queries"]
    result = [[] for _ in queries]
    model = {"method": "local.lsa.v1", "seed": 37, "sklearn": sklearn.__version__, "dimensions": 0}
    if not docs or not any(d["features"] for d in docs):
        return {"model": model, "items": result}
    tfidf = TfidfVectorizer(analyzer=identity, max_features=16000, dtype=np.float32)
    matrix = tfidf.fit_transform(d["features"] for d in docs)
    dims = min(32, matrix.shape[0] - 1, matrix.shape[1] - 1)
    if dims < 1:
        return {"model": model, "items": result}
    svd = TruncatedSVD(n_components=dims, n_iter=5, random_state=model["seed"])
    embeddings = normalize(svd.fit_transform(matrix))
    model["dimensions"] = dims
    q_vectors = normalize(svd.transform(tfidf.transform(q["features"] for q in queries)))
    for i, query in enumerate(queries):
        scores = embeddings @ q_vectors[i]
        # Calls sort documents by ID first, so an exact tie is resolved by ID.
        for j in np.argsort(-scores, kind="stable"):
            doc = docs[j]
            if doc["id"] == query["id"] or doc["root"] == query["root"]:
                continue
            if scores[j] <= 0.00001:
                break
            result[i].append({"id": doc["id"], "cosine": round(float(scores[j]), 6)})
            if len(result[i]) == data["limit"]:
                break
    return {"model": model, "items": result}


if __name__ == "__main__":
    print(json.dumps(rank(json.load(sys.stdin)), allow_nan=False))
