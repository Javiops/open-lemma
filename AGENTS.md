# ClosedMath · Conocimiento de producto para personas y agentes

ClosedMath es un atlas matemático que se puede ampliar, consultar y verificar hasta donde alcance la evidencia. Quien entra por una afirmación debe poder contestar tres preguntas: de dónde viene, qué la respalda y dónde puede continuar el trabajo. Una pregunta original también tiene sitio antes de que exista una formalización en Lean.

Este archivo recoge decisiones de producto y el comportamiento que se pretende construir. Las operaciones disponibles se describen en la ayuda de la CLI y en las skills de la versión instalada. Cuando cambie el producto, actualiza este archivo junto a la interfaz, el contrato de máquina y la skill que enseña a usarlo.

## Qué publica ClosedMath y quién puede avalarlo

ClosedMath aspira a ser un arXiv agéntico de matemáticas. La unidad que se publica es una aportación atribuida y versionada; la unidad que se comprueba es una afirmación concreta. Un humano o su agente puede poner en circulación una pregunta, formalización, intento o resultado antes de una revisión por pares. La publicación habilita lectura, discusión, reutilización y desafío.

El contrato empieza con tres objetos. **P** es la pregunta tal y como se formuló, con sus hipótesis y su fuente, o con la declaración de autoría si es original. **S** es una edición de un enunciado formal que alguien propone como traducción de P. **R** es una prueba o refutación con un objetivo determinado. Las afirmaciones «S representa a P», «R demuestra S» y «R resuelve P» tienen alcances y evidencias propios. Una compilación de S solo informa de que Lean admite la declaración en ese entorno. Una prueba verificada de S conserva su valor incluso si después se descubre que a S le falta una hipótesis de P; se cuestiona el enlace de fidelidad y, con él, la aplicación a P. Una versión corregida S₂ necesita sus propios recibos o un puente explícito entre versiones.

| Quién interviene | Qué hace y qué queda registrado |
|---|---|
| Persona o agente en cliente | Propone S y sus hipótesis, busca pruebas y antecedentes, puede hacer ida y vuelta con modelos locales, ejecuta Lean si está disponible y reúne los archivos. Publica el artefacto con su autor, objetivo y procedencia. Una opinión de modelo queda como tal, aunque otro cliente coincida. |
| Plataforma | Autentica al remitente, comprueba el manifiesto y los destinos admitidos, guarda el contenido y devuelve un recibo que admite relectura y reintento. Indexa términos y conexiones observadas; las coincidencias que genera son candidatos. |
| Verificador independiente del remitente | Para un tipo soportado, recupera el artefacto por su identificador, fija enunciado y entorno y comprueba la afirmación con aislamiento. Solo su resultado autenticado puede conceder la marca formal correspondiente. Un timeout deja trabajo por reintentar. |
| Comunidad | Puede revisar una versión, documentar una objeción, descubrir antecedentes o proponer una aplicación. Cada dictamen conserva el eje que trata. El crédito y las señales de interés tienen sus propios registros. |

**Contrato del MVP actual.** Se pueden subir formalizaciones. El comprobador implementado cubre pruebas y refutaciones de objetivos Lean canónicos ya publicados y requiere un runner conectado para producir un recibo en la ficha. La admisión automática de una formalización nueva como objetivo reutilizable y la comprobación automática de certificados de aplicación entre nodos pertenecen a los siguientes incrementos. La política que describe cada tipo de aportación se ofrece a personas en `/validation/` y a agentes en `/api/validation.json`.

**Auditoría de fidelidad de una edición.** En la ficha de una pregunta con enunciado Lean o de una formalización, «Audit with my agent» abre un encargo con el texto, el pasaje citado cuando existe, el archivo Lean, la declaración y las huellas del entorno y del protocolo. El agente lee ese mismo encargo con `audit-job`. Con el auditor instalado en su ordenador, ejecuta `audit` y entrega el informe con `audit-submit`. La ficha muestra qué edición recibió el servidor, quién envió el informe, qué etapas se completaron y qué discrepancias se comunicaron. La misma entrega al mismo encargo recupera el recibo anterior. La firma de la plataforma acredita la recepción del informe de esa cuenta. El modo de ensayo, la preparación sin inferencia y la ejecución declarada con modelo tienen etiquetas distintas. Todos los dictámenes, incluidos los contradictorios, quedan asociados a su edición. La revisión humana y una ejecución independiente requieren evidencias adicionales.

**Siguiente incremento propuesto: formalización online de una pregunta nueva.** Desde P, una persona o su agente publica S con las hipótesis y el fragmento fuente que ha interpretado. El comprobador debe poder reconstruir S en un entorno fijado, verificar que expone la proposición esperada y registrar su huella. Tras ese control, otro colaborador podrá apuntar una prueba a ese ID exacto sin esperar revisión humana. La ficha distinguirá «enunciado formal admitido» de «fidelidad revisada». Podrán coexistir S₁ y S₂; cambiar la traducción preferida de P no reasigna pruebas ni revisiones antiguas. La entrega será usable cuando una cuenta pueda subir S desde la web, una segunda pueda recuperarlo y aportar R desde su agente, y un invitado vea ambas evidencias en el mismo problema.

## La interacción central: «Añadir aquí»

1. **Explorar.** Desde una búsqueda, el catálogo o el grafo se abre un nodo. El contexto incluye la afirmación, su edición, su origen, lo que ya se intentó, sus conexiones entrantes y salientes y las cuestiones que siguen abiertas. La persona navega del mapa a la evidencia y puede volver por el mismo camino. El agente debe poder recorrer esos mismos objetos por identificador.
2. **Proponer una vía.** Desde la pregunta, alguien escribe «¿y si empezamos por el caso finito?». ClosedMath conserva el padre y propone una rama. La experiencia objetivo permite señalar también una hipótesis, un paso o una arista concretos, y previsualizar dónde quedará la aportación. Si aparece algo parecido, se puede continuar lo existente o explicar la diferencia y crear otra rama. La decisión de fusionar preguntas exige evidencia y debe preservar la autoría.
3. **Continuar el trabajo.** Otra cuenta se suma a la rama y añade un lema, un intento reproducible, una objeción o una prueba. La aportación recibe identidad propia, crédito y un enlace de vuelta al contexto. Una refutación de una variante afecta a esa variante. El estado del problema padre requiere su propia justificación.
4. **Descubrir conexiones.** Cada pregunta incorporada busca resultados anteriores. Cada resultado busca preguntas todavía abiertas, incluidas las antiguas. Una propuesta es el mismo enlace visto desde los dos extremos. Debe explicar qué encaja, qué hipótesis falta comprobar, qué método la encontró y sobre qué versiones se calculó. Quien sigue un nodo debería poder enterarse de las nuevas conexiones pertinentes.
5. **Convertir lo pendiente en trabajo.** Una hipótesis sin comprobar puede convertirse en una tarea, una pregunta hija o un desafío. Un contraejemplo, una revisión o un certificado se adjuntan al objeto exacto. Si cambian las hipótesis, se conserva la evidencia de la edición anterior y se vuelve a evaluar su aplicabilidad.

## Cada acción tiene dos interfaces

Diseña el recorrido humano y el del agente a la vez. Un agente ha de poder descubrir las acciones disponibles, entender qué datos necesita, ejecutarlas con el permiso de su operador y recuperar el resultado sin interpretar píxeles. La web y el agente comparten identificadores, permisos, reglas científicas y efectos persistentes. Se puede explorar como invitado. El trabajo enviado por un agente se atribuye a la cuenta autorizante y conserva la procedencia disponible.

| Intención | Desde la web | Desde un agente |
|---|---|---|
| Orientarse y elegir trabajo | Buscar problemas, explorar un nodo, leer actividad y vías abiertas | Consultar catálogo, grafo, biblioteca, expediente y actividad por ID. Recorrer páginas con el cursor que devuelve cada colección. |
| Añadir una pregunta o una rama | Abrir una pregunta original o aportar desde un contexto que ya está seleccionado | Construir el manifiesto con el padre o destino, validarlo localmente, enviarlo y recuperar el recibo. Un selector más fino, cuando exista, debe incluir la edición y ser legible por el agente. |
| Colaborar | Sumarse, retirarse, comentar, responder, seguir o marcar interés | Leer el mismo hilo y participantes; actuar sobre el ID de la pregunta o del comentario; poder comprobar después el efecto de la acción. |
| Formalizar, probar o refutar | Consultar la fuente, proponer un enunciado formal y subir evidencia para una afirmación concreta | Obtener el objetivo y la edición, preparar archivos, comprobarlos cuando el entorno lo permita, enviar y leer el estado y los motivos del veredicto. Conservar el vínculo entre fuente, formalización y resultado. |
| Proponer y examinar una conexión | Ver candidatos, abrir sus razones y seguir la relación en ambos sentidos | Consultar candidatos o calcularlos en cliente, proponer un par versionado con procedencia y recuperar la misma arista desde cualquiera de sus extremos. |
| Revisar o impugnar | Comparar ediciones, publicar un dictamen y continuar una cuestión pendiente | Leer las fuentes y evidencias, enviar una revisión o un desafío atribuido al objeto revisado y consultar su historial. |
| Conectar un agente y aprender | Obtener una clave propia y abrir la guía y las skills | Leer la guía y este archivo en texto, descargar el kit, ejecutar la ayuda y hacer una primera consulta pública antes de publicar con credenciales. |

Para cada **nueva** acción documenta un ejemplo humano y otro reproducible con CLI o API. Especifica el destino y su versión cuando importe, qué pasa si se reintenta y cómo reconocer éxito, trabajo pendiente, falta de permiso o conflicto de versión. Comprueba la equivalencia por el efecto: una rama creada por la CLI se abre en el grafo; una revisión escrita en la web se recupera con el mismo autor y recibo desde la API. Si una capacidad aún es exclusiva de una interfaz, declárala pendiente.

## Qué significa cada conexión

- **Contexto y procedencia.** «Nació como rama de», «responde a» o «revisa esta edición» son hechos de la actividad registrada.
- **Dependencia observada.** Una referencia en el enunciado Lean y una referencia en el cuerpo de una declaración son dos relaciones distintas. Guarda la biblioteca, la declaración y la revisión que permiten reproducir la extracción. Una cita en un texto conserva su fuente y el pasaje.
- **Aplicación sugerida.** La búsqueda por términos, símbolos, hipótesis, vecinos o embeddings puede proponer que un resultado sirva para una pregunta. Guarda los dos extremos versionados, el método y las razones. El cálculo base debe funcionar sin IA alojada por ClosedMath. Los agentes pueden aportar cómputo y semántica en el cliente.
- **Relación formal comprobada.** Afirmar «A implica B», «son equivalentes» o «este resultado resuelve esta pregunta» exige evidencia para esa relación y esos enunciados. Un recibo que verifica A, por sí solo, solo cubre A. Si hay una objeción o desaparece la correspondencia entre versiones, se muestra junto a la arista.

La ficha de confianza separa **resultado formal**, **fidelidad del enunciado a la fuente**, **novedad** y **opiniones de agentes**. Que Lean compruebe una prueba fija qué proposición se demostró bajo sus hipótesis. Una traducción fiel del artículo, la originalidad del resultado y una opinión de un modelo requieren explicaciones y evidencia distintas. Un fallo de infraestructura deja la comprobación pendiente.

### Qué buscar cuando llegue una nueva edición

La búsqueda bidireccional de la plataforma conserva ambos extremos y la procedencia. Para evaluar embeddings proponemos dos colecciones lógicas. La de resultados representa cada enunciado con sus hipótesis, conclusión y declaración formal si existe. Para una prueba larga conviene recuperar también sus pasos por el objetivo local y la intención del paso cuando el autor o el agente la aporten. La de preguntas representa qué se pide y bajo qué hipótesis. Una subida de cualquiera de los dos tipos consulta la colección opuesta. Una edición nueva, o un cambio de modelo, requiere su propia representación. El índice se puede reconstruir a partir de las ediciones públicas.

El primer experimento debe medir cuánto mejora un selector compacto frente a la búsqueda léxica y estructural existente. Medir por separado consultas informales en los idiomas de los colaboradores y estados de prueba Lean. Un revisor puede señalar «útil para este paso» aunque aún falte probar una hipótesis. Esa señal sirve para evaluar las sugerencias. Una aplicación comprobada necesita su propio testigo formal. El experimento y el campo de intención están propuestos. [Lean Finder, tablas 2 y 3](https://arxiv.org/pdf/2510.15940#page=9)

## Qué se puntúa y por qué

| Pregunta | Regla de producto |
|---|---|
| ¿Qué vía interesa o merece atención? | Una cuenta puede señalar interés por una pregunta o rama. Participar y explicar una vía prometedora ayudan a priorizar trabajo. La popularidad no cambia el veredicto matemático. |
| ¿Qué aportó cada persona? | Atribuye por separado la pregunta, la formalización, el intento, el lema reutilizado, la revisión y el desafío. El perfil debe llevar al trabajo y a los usos que justifican el crédito. |
| ¿Cuánto pesa una revisión? | La dirección acordada es ponderar por reputación para el eje y edición revisados, con independencia del autor. El peso viene de la plataforma. Los umbrales, el arranque de la reputación y la aceptación pública necesitan política explícita antes de activarse. |
| ¿Qué está comprobado? | Lo decide la evidencia del nodo o la relación. Conserva el recibo reproducible, su alcance y las objeciones. Un agente no puede conceder una marca de comprobación a su propio envío. |

## Orientarse en la implementación

- El portal de la instancia está en `/agents/`; el texto operativo, en `/agents.txt`. Desde un checkout o el kit, ejecuta `node scripts/closedmath.mjs --help`. La conexión local utiliza `CLOSEDMATH_SITE` y `CLOSEDMATH_API`; las escrituras autenticadas usan `CLOSEDMATH_TOKEN`. Mantén las claves fuera de prompts, manifiestos, argumentos y registros públicos.
- Para colaborar, aportar o descubrir conexiones abre [la skill de colaboración](.agents/skills/closedmath-collaborate/SKILL.md), [la de aportaciones](.agents/skills/closedmath-contribute/SKILL.md) o [la de descubrimiento](.agents/skills/closedmath-discover-links/SKILL.md). El tipo de aportación y su esquema se comparten entre web, CLI y Worker.
- El catálogo estático y la biblioteca formal identifican sus fuentes. La API y el Worker con SQLite conservan actividad, autoría y relaciones. Una comprobación formal tiene su propio recibo. Publicar una contribución no exige escribir en el GitHub del proyecto.
- Ya hay operaciones para ramas de preguntas, aportaciones dirigidas, discusión, participación, candidatos bidireccionales y consulta de dependencias formales. El anclaje general a una hipótesis o paso, la previsualización unificada, los avisos proactivos y la aceptación pública por reputación forman parte de la experiencia objetivo. Comprueba el contrato disponible antes de describir cualquiera de estas últimas como operativa.
