#!/usr/bin/env python3
import html
import json
from pathlib import Path
here = Path(__file__).resolve().parent
sample = json.loads((here / 'fixtures/mathlib-sample.json').read_text())
esc = html.escape
names = {d['name'] for d in sample['declarations']}
sections = []
for d in sample['declarations']:
    refs = []
    for r in d['references']:
        name = esc(r['name'])
        target = f'#{name}' if r['name'] in names else ''
        label = f'<a href="{target}">{name}</a>' if target else name
        refs.append(f'<tr><td>{label}</td><td>{esc(", ".join(r["positions"]))}</td><td>{esc(r["module"] or "sin resolver")}</td><td>{"interno" if r["inSample"] else "fuera de muestra"}</td></tr>')
    sections.append(f'<details id="{esc(d["name"])}" {"open" if d["name"] == "Nat.unpair_add_le" else ""}><summary>{esc(d["name"])}</summary><p>{esc(d["kind"])} · {esc(d["bodyStatus"])}</p><pre>{esc(d["statement"])}</pre><p><a href="{esc(d["source"]["url"])}">Fuente fijada por commit</a> · línea {d["source"]["line"] or "no disponible (generada/sin rango)"}</p><table><thead><tr><th>Constante referenciada</th><th>Canal</th><th>Módulo</th><th>Extremo</th></tr></thead><tbody>{"".join(refs)}</tbody></table></details>')
text = f'''<!doctype html><html lang="es"><meta charset="utf-8"><meta name="viewport" content="width=device-width"><title>Muestra matemática ClosedMath</title><style>body{{max-width:1100px;margin:40px auto;padding:0 20px;font:16px/1.5 system-ui;color:#222}}pre{{white-space:pre-wrap;background:#f5f4f0;padding:16px}}table{{border-collapse:collapse;font-size:13px}}td,th{{border:1px solid #ccc;padding:6px;text-align:left}}details{{margin:20px 0}}summary{{cursor:pointer;font-weight:bold}}a{{color:#862525}}</style><h1>Emparejamiento de naturales · mathlib</h1><p>Revisión <code>{sample["revision"]}</code> · Lean 4.37.0-rc1. Módulo completo observado: 39 constantes; 24 con rango fuente y 15 sin rango propio.</p><p><strong>Ejemplo:</strong> <a href="#Nat.unpair_add_le">Nat.unpair_add_le</a> referencia Nat.add_le_pair en su cuerpo, pero no en su enunciado. El enunciado sí referencia Nat.unpair. <a href="Pairing.lean">Fuente local completa</a> · <a href="mathlib-sample.json">JSON y huellas</a> · <a href="verification.json">Verificación</a>.</p><p>«type» es aparición directa en el tipo elaborado; «value» es aparición directa en el cuerpo compilado. No son implicación, dependencia indispensable, equivalencia entre bibliotecas ni aplicación comprobada a una pregunta. Las apariciones dentro de tipos de variables ligadas del cuerpo también cuentan como value. No se desdoblan definiciones ni se toma cierre transitivo.</p>{"".join(sections)}</html>'''
(here / 'fixtures/example.html').write_text(text)
