# Muestra matemática de ClosedMath

Esta entrega local captura **todas las 39 constantes cuyo módulo de definición es
`Mathlib.Data.Nat.Pairing`** en el entorno compilado importado con `importAll=true`.
No es una ingestión de toda mathlib. El fichero fuente tiene 185 líneas: define el
emparejamiento de naturales y demuestra inversión, inyectividad, cotas, monotonía
y reindexación de supremos y uniones. No se usaron servicios de IA.

- Proyecto: [mathlib4, revisión 31ce06eaadf4a200c0e1407c5f10953cf606b8f8](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8).
- Toolchain: `leanprover/lean4:v4.37.0-rc1`; Lean commit `0b77e12952ad39077d80d8bd6b66d601f225c321`.
- Plataforma de extracción: macOS arm64; la versión completa queda en el JSON.
- [Corpus JSON](fixtures/mathlib-sample.json), [ejemplo navegable sin servidor](fixtures/example.html),
  [fuente local con licencia](fixtures/Pairing.lean), [verificación](fixtures/verification.json).
- 34 constantes de clase theorem y 5 de clase definition, incluyendo auxiliares.
  24 tienen rango de nombre en `.ilean`; 15 no lo tienen. Esto no implica que
  las 15 sean teoremas escritos por una persona: incluye ecuaciones, dual y auxiliares.
- 280 referencias de enunciado y 940 de cuerpo: **1.220 aristas tipadas**.
  Hay 34 internas de enunciado y 63 internas de cuerpo. Los demás extremos
  se conservan con módulo de procedencia, sin inventar sus declaraciones en la muestra.
  Los 273 nombres referenciados distintos tienen módulo resuelto. Las 39 constantes tienen cuerpo disponible.

## Semántica y algoritmo

`Extract.lean` reutiliza exactamente las operaciones de `scripts/MatchingRefs.lean`
sin modificarlo. Importa el módulo con `Lean.importModules`, `importAll=true`,
`loadExts=false`, sin ejecutar inicializadores importados. Enumera las constantes
por `Environment.getModuleIdxFor?`, no por prefijo del nombre. Esto incluye privados.
Sobre `ConstantInfo.type` y, por separado, `value? (allowOpaque := true)`, aplica
`Expr.getUsedConstants`, elimina repeticiones y ordena por nombre completo.

El recorrido atraviesa aplicaciones, dominios y cuerpos de lambdas/forall,
tipos/valores/cuerpos de lets y metadatos de expresión. Cuenta `.const` y también
el nombre del tipo estructural de `.proj`. No desdobla definiciones ni calcula
cierre transitivo. `valueRefs` incluye referencias en tipos de variables ligadas
del cuerpo, argumentos implícitos y términos generados por tácticas; no equivale
a las palabras escritas por el autor ni a instrucciones de máquina ejecutadas.
La multiplicidad, posición exacta dentro del Expr y secuencia de táctica se pierden.

`typeRefs` y `valueRefs` pueden solaparse. `valueRefs=null` significa que la API
no devolvió cuerpo; `[]` significa que sí hubo cuerpo pero sin constantes.
`bodyStatus` diferencia `axiom`, `no_value` y `available`. Un cuerpo opaco puede ser
accesible con `allowOpaque`; no se infiere su disponibilidad sólo de `kind`.
Los cinco casos controlados de `ReferenceCases.lean` comprueban estas distinciones.
No hay cuerpos ausentes en este módulo de mathlib.

`statement` es pretty-print del tipo elaborado con nombres completos;
`statementExpr` conserva texto del Expr con universos/argumentos implícitos. No son
la redacción humana original. La fuente original está copiada y enlazada por commit.
Los rangos `.ilean` se convierten de base cero a línea base uno. Sin rango se da
`line=null` y enlace de módulo, sin inventar líneas para auxiliares.

Los imports de `Sqrt` e `Image` aparecen en `directModuleImports`, separados de las
aristas entre declaraciones. La revisión de mathlib y su manifiesto fijan las
revisiones de paquetes; las referencias a Init/Lean pertenecen al toolchain,
no son declaraciones de mathlib. La identidad lógica de un registro es
`project + revision + name`; no mezclar resultados de revisiones diferentes.

## Reglas de evidencia

1. `statement_reference(A,B)` certifica aparición directa de B en el tipo elaborado de A.
2. `body_reference(A,B)` certifica aparición directa de B en el cuerpo compilado disponible de A.
   En teoremas puede etiquetarse `proof_reference`; una definición de datos también tiene cuerpo
   y no debe presentarse como prueba de una proposición.
3. Ninguna de ambas certifica que B sea indispensable ni proporciona una prueba nueva de `A → B`.
   No invertir aristas ni presentar un camino transitivo como una referencia directa.
4. Un import es relación entre módulos. Una cita humana exige pasaje y extremos precisos.
   Similitud léxica, estructural o de embeddings sólo propone candidatos.
5. Una equivalencia entre bibliotecas exige extremos versionados, traducción de símbolos,
   hipótesis y una prueba o evidencia específica revisable. No se ha construido aquí ningún puente.
6. Aplicar un resultado a una pregunta exige el enunciado versionado de la pregunta,
   sustitución explícita, comprobación de todas las hipótesis y conclusión resultante.
   Recuperación de un candidato no satisface esos requisitos.
7. Fuera de muestra no significa inexistente; no observado en una prueba no significa irrelevante
   o falso. No se han ingerido Metamath ni Stacks y no se usan como validación indirecta.

[12 casos de decisión](fixtures/semantic-cases.json) incluyen aciertos, inversión de
arista, confusión entre canales, camino transitivo, parecido sin referencia y
certificados de aplicación/equivalencia/indispensabilidad que deben quedar sin certificar.
Los negativos rechazan **esa relación o evidencia**, no toda aplicabilidad matemática.

Ejemplo: [Nat.unpair_add_le, fuente fijada línea 154](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Data/Nat/Pairing.lean#L154)
tiene enunciado `(unpair n).1 + (unpair n).2 ≤ n`. Su cuerpo usa directamente
`Nat.add_le_pair` y `Nat.pair_unpair`; el enunciado usa `Nat.unpair`, no `Nat.add_le_pair`.
La prueba fuente es `(add_le_pair _ _).trans_eq (pair_unpair _)`. En cambio,
`Nat.left_le_pair → Nat.unpair_lt` no es una arista directa aunque existe un camino
por `Nat.unpair_left_le`. Todos estos casos están contrastados con el JSON compilado.

Además, [ApplicationCases.lean](fixtures/ApplicationCases.lean) comprueba una
aplicación positiva de `Nat.pair_lt_pair_left` con su hipótesis estricta y demuestra
formalmente que sustituir `a < b` por `a ≤ b` no autoriza la conclusión estricta.
El contraejemplo usa `a = b = c = 0`, pues una aplicación errónea daría
`Nat.pair 0 0 < Nat.pair 0 0`. Estos dos casos se compilan en el verificador.

## Evaluación retenida

`evaluation.py` congela un universo de **21 teoremas con rango fuente**, excluye
autorreferencias y selecciona las ocho consultas que tienen alguna referencia de
cuerpo a otro candidato del universo. Hay 12 pares positivos observados. El orden
hash fijo de consultas separa cuatro para desarrollo y cuatro retenidas, con seis
pares en cada grupo; los candidatos pueden ser compartidos. Las restantes
consultas no se convierten artificialmente en negativos.

[Entradas de ranking](fixtures/retrieval-inputs.json) sólo contienen IDs opacos,
tipos elaborados y split; no nombres de teorema, cuerpos, vecinos ni orden fuente.
Los símbolos matemáticos de los tipos se conservan. [Gold separado](fixtures/retrieval-gold.json)
contiene etiquetas conocidas y advertencias; no usarlo como entrada ni para ajustar
parámetros sobre heldout. El corpus público contiene las etiquetas, de modo que la
retención es un protocolo local, no una garantía de secreto. No se reclama
representatividad estadística de cuatro consultas ni verdad negativa para pares no observados.

`baseline.py` usa TF-IDF/coseno con configuración fija, sin ajuste con etiquetas:
recuperó **3/6 pares retenidos en top 5** (recall 0,50), con acierto en 3/4 consultas.
La expectativa uniforme de recall es 5/20 = 0,25. Desarrollo: 4/6, acierto en 3/4.
[Informe completo y tiempo real](fixtures/baseline-results.json). Esto mide recuperación
de usos observados, no utilidad matemática ni precisión sobre negativos verdaderos.
El benchmark LSA de CTO2 tiene otro universo/filtro y no se compara directamente con éste.

## Reproducción

Requiere Python 3, Git y los binarios oficiales de Lean del toolchain fijado.
Los binarios del piloto están en
`/private/tmp/closedmath-pilot.eUpKoI/lean-4.37.0-rc1-darwin_aarch64/bin`.
Se reutilizaron; no había mathlib compilada accesible en la caché localizada.
Se obtuvo la revisión oficial y su caché transitiva (474 archivos descargados y descomprimidos).
La caché inicial intentó escribir en `~/.cache/mathlib` y falló por permisos;
se resolvió fijando `MATHLIB_CACHE_DIR` dentro de `/private/tmp`.

Desde la raíz del repositorio, para usar los artefactos de esta sesión:

```sh
python3 scripts/math_corpus/generate.py --mathlib /private/tmp/closedmath-mathlib-31ce06 --lean-bin /private/tmp/closedmath-pilot.eUpKoI/lean-4.37.0-rc1-darwin_aarch64/bin
python3 scripts/math_corpus/verify.py --mathlib /private/tmp/closedmath-mathlib-31ce06 --lean-bin /private/tmp/closedmath-pilot.eUpKoI/lean-4.37.0-rc1-darwin_aarch64/bin
python3 scripts/math_corpus/evaluation.py
python3 scripts/math_corpus/baseline.py
python3 scripts/math_corpus/render_example.py
python3 scripts/math_corpus/finalize.py
```

Para preparar una caché nueva (ajustar sólo ruta del binario/plataforma de Lean):

```sh
export PATH=/ruta/a/lean-4.37.0-rc1/bin:$PATH
git clone --depth 1 --branch v4.37.0-rc1 https://github.com/leanprover-community/mathlib4.git /private/tmp/closedmath-mathlib-31ce06
cd /private/tmp/closedmath-mathlib-31ce06
git rev-parse HEAD
# Debe dar 31ce06eaadf4a200c0e1407c5f10953cf606b8f8
MATHLIB_CACHE_DIR=/private/tmp/closedmath-mathlib-cache lake exe cache get Mathlib/Data/Nat/Pairing.lean
```

`generate.py` rechaza otra revisión, fuentes modificadas o versión Lean incorrecta.
Registra SHA-256/tamaño de fuente, toolchain, manifiesto, `.olean`, `.olean.private`,
`.olean.server`, `.ilean` y extractores. Los binarios `.olean` siguen en caché,
no se fingen incluidos en el repositorio. Sus bytes pueden depender de plataforma/toolchain;
los datos semánticos son el objeto de la comparación. El manifiesto de entrega
`SHA256SUMS` cubre scripts, fuente, corpus, ejemplo y resultados.

`verify.py` contrasta las 39 declaraciones una a una con MatchingRefs, recompila el
módulo desde fuente y compara sus filas semánticas con la caché; también recompila
los casos controlados. La recompilación confía en los imports compilados y no es una
recompilación completa de mathlib. La ausencia comprobada de `sorryAx` y dos
constantes de confianza en referencias directas no es una auditoría transitiva de axiomas.
El primer overlay de recompilación falló porque Lean elige la primera raíz Mathlib y
no busca dependencias ausentes en una segunda raíz. El verificador enlaza los módulos
sin cambios dentro del overlay para comprobar realmente el módulo recién construido.

## Alcanzado y pendiente

Alcanzado: corpus local versionado de un módulo completo accesible, procedencia,
separación de referencias, fuente navegable, casos de semántica y evaluación retenida.
La comprobación automática y sus resultados reales se registran en `verification.json`.
Pendiente: cobertura de más módulos/subáreas, auditoría transitiva de axiomas,
puentes entre bibliotecas y aplicaciones a preguntas con pruebas específicas.
La integración de índice/cliente pertenece a CTO1/CTO2; estos ficheros no prueban por
sí mismos que la app los haya ingerido. No se publicó en GitHub ni se contactó a terceros.
