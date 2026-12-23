# Cinco resultados reutilizables de Collatz

Omar Javier Said Duran · 21 de diciembre de 2026 · V1 · Preprints de acceso abierto

[Descargar las cinco referencias en BibTeX](CITAR.bib) · [Inventario de Zenodo](PUBLICADOS.tsv) · [Evaluación de antecedentes](PROPUESTA.md)

En los cuatro primeros artículos, el atajo $T$ divide los pares por dos y lleva los impares a $(3x+1)/2$. El quinto usa el mapa clásico y mantiene separados los recuentos de divisiones y pasos impares. Cada DOI de versión identifica el PDF y su suplemento exactos. Los DOI de concepto que constan en los recibos permiten seguir versiones posteriores.

## Artículos

| Nº | Resultado que se puede citar | Versión en Zenodo | Material de reproducción |
|---|---|---|---|
| 1 | Criterio de cobertura para fijar la clase de origen, el destino, la longitud y el número de impares | [Sharp deadlines for Collatz preimages with prescribed odd counts](https://doi.org/10.5281/zenodo.25499827) | [Guía, Lean y certificados](plazos/supplement/README.md) · [Recibo](plazos/deposito.json) |
| 2 | Orden de la densidad de la primera reunión en cada fecha grande y error en intervalos | [The first meeting with a smaller Collatz orbit at each sufficiently large time](https://doi.org/10.5281/zenodo.25501036) | [Guía, Lean, ejemplos y tabla](encuentros/supplement/README.md) · [Recibo](encuentros/deposito.json) |
| 3 | Existencia, identidad y cotas de la constante de cola para la máxima ganancia inversa | [The tail constant for maximum gain in the inverse Collatz tree](https://doi.org/10.5281/zenodo.25500472) | [Guía, Lean y recuento](ganancia/supplement/README.md) · [Recibo](ganancia/deposito.json) |
| 4 | Bloques sincronizados cerca de varias fracciones diádicas de una semilla | [Synchronized Collatz blocks near dyadic fractions of a prescribed start](https://doi.org/10.5281/zenodo.25501296) | [Suplemento reproducible](https://zenodo.org/records/25501296/files/said-duran-2026-blocks-supplement.zip?download=1) |
| 5 | Distribución de las diferencias de recuentos en una clase de reunión | [Relative clock residues within Collatz meeting classes](https://doi.org/10.5281/zenodo.25501594) | [Suplemento reproducible](https://zenodo.org/api/records/25501594/files/said-duran-2026-clocks-supplement.zip/content) |

## Dónde encontrar cada argumento

Las páginas señalan el comienzo del enunciado en el PDF de la versión 1. La primera columna da la clave de [BibTeX](CITAR.bib).

| Clave | Resultado principal | Otras piezas que pueden citarse por separado |
|---|---|---|
| `SaidDuran2026Deadlines` | Teorema 1, p. 1. Peso mínimo y plazo exacto a ese peso. | Teorema 4, p. 2. Criterio de cobertura. Teorema 5, p. 3. Umbral para 18 impares módulo 589824. |
| `SaidDuran2026Meetings` | Teorema 1, p. 1. Primera reunión en una fecha exacta, incluso antes del descenso y a gran altura. | Teorema 2, p. 2. Error en intervalos. Teorema 9, p. 9. Criterio para progresiones. Corolario 12, p. 13. Clasificación módulo 589824. |
| `SaidDuran2026Gain` | Teorema 1, p. 1. Límite, identidad, cotas y convergencia de los incrementos del segundo momento. | Lema 2, p. 4. Cota polinómica por clases de parada. Corolario 3, p. 7. Error al truncar la profundidad. |
| `SaidDuran2026Blocks` | Teoremas 1 y 2, p. 1. Construcción a varias escalas y obstrucción para radio fijo. | Lema 4, p. 2. Tabla de siete impares. Lema 5, p. 3. Cota para los destinos costosos. |
| `SaidDuran2026Clocks` | Teorema 1, p. 1. Equidistribución condicional dentro de una clase de reunión. | Lema 2, p. 2. Comparación en grupos abelianos finitos. Corolario 3, p. 3. Sincronización para listas finitas de relojes. Corolario 4, p. 4. Densidad nula con desfases acotados. |

## Hipótesis y alcance de las comprobaciones

### 1. Plazos y pesos

Para $M=2^J3^K>1$ se eligen $d,w$ antes de fijar el resto del origen y el destino positivo coprimo con tres. El origen puede elegirse después. Se admite haber pasado antes por el destino. El peso universal mínimo es $J+1$ y, a ese peso, el plazo mínimo es $J+2\cdot 3^{K+J}$. Para $M=589824$ hacen falta 774 840 994 pasos con 17 impares y 238 977 con 18. El suplemento incluye el criterio, la necesidad y los certificados de los casos numéricos. Se cotejaron los 16 830 tramos de los certificados del Victus. Se recompilaron los 22 módulos de Lean y se comprobaron 68 consultas de axiomas.

### 2. La primera reunión en una fecha individual

$H(x)$ es la primera fecha de la órbita de $x$ que comparte sitio con la trayectoria de algún positivo menor, sin cota para el tiempo de éste. Para $j$ suficientemente grande la densidad de $H=j$ está entre dos múltiplos positivos de $F(j)=2^{(H_2(\log_3 2)-1)j}/(1+j)^{3/2}$. Se fija $j$ antes de tomar densidad natural. El umbral queda implícito.

El teorema 9 permite verificar el mismo orden en progresiones. En el caso global basta el representante 1 con cero pasos. Para las 6800 clases de [fase 4](https://doi.org/10.5281/zenodo.25471307) se verificaron por separado los representantes y 15 060 inicios del segundo control. Al añadir las 15 clases geométricas, la lista ordenada coincide byte a byte con el archivo `data/open16.txt` del suplemento de fase 4. El artículo sitúa el resultado frente a las cotas de cola de [Weaver](https://rstation.ai/problems/collatz/papers/178/v1) y [la comparación con −2](https://rstation.ai/problems/collatz/papers/337). El recuento en intervalos y la construcción completa están escritos en el artículo. Siete módulos Lean, con 17 consultas, cubren la comparación de paridades, la ventaja con retrasos y las identidades de estado. Los recuentos de enteros son controles externos.

### 3. Ganancia máxima

Para una raíz de Haar en los enteros ternarios, $G$ es el supremo de $3^r/2^d$ sobre las palabras inversas legales. La raíz se cuenta una sola vez. El límite $c=\lim_{K\to\infty}K^2\Pr(G>K)$ existe y satisface $0,3524032414<c<0,5403433441$. La existencia y la positividad se demuestran sin recuento. Las cotas más estrechas usan aritmética racional y enumeración hasta profundidad 30. Se cotejó el incremento del segundo momento de profundidad 30 con el recuento independiente del laboratorio. Para las profundidades 1, 10 y 12 se reprodujo la ley por recurrencia directa. El control formal reproduce cinco módulos y 18 consultas sobre partes algebraicas. El argumento de renovación y el recuento quedan fuera de Lean. El corolario de profundidad deja abierto el régimen de transición.

El mínimo de $P_0(s)$ en $[1,3/2]$ es $6/5$. La versión publicada, la [nota de trabajo](../../depuracion/zorro20261213/MOMENTO_TERNARIO.md) y su [control](../../depuracion/zorro20261213/control_momento_ternario.py) usan ese extremo. El ajuste mantiene las cotas finales.

### 4. Bloques y escalas

El cuarto artículo construye bloques consecutivos cerca de fracciones $x/2^j$ que llegan al mismo punto con el mismo número de impares. Una vez fijados la longitud y el alineamiento, se trabaja fuera de un conjunto de suma de recíprocos finita. El número de escalas y el plazo del origen crecen como $\log\log x$. En la escala $x/2$ todo radio fijo falla en un conjunto de suma de recíprocos divergente. Se regeneraron las 2 187 filas de la tabla de siete pasos impares y se comprobaron por iteración directa. El control de las dos identidades hacia delante abarca las profundidades 0 a 16. Los ocho módulos de Lean, con 21 consultas de axiomas, cubren la tabla, los momentos y la cota de destinos costosos. La construcción de los bloques, la suma de recíprocos y la obstrucción para radio fijo se demuestran en el texto.

### 5. Desfases de relojes

Para dos órbitas del mapa clásico que se encuentran se toma la diferencia de sus pares de recuentos hasta un sitio común. El artículo da equidistribución en cada cociente finito de $\mathbb Z^2$ que anula los retornos del representante. La ley es condicional a la clase de reunión y se conserva en progresiones fijas. Se reprodujeron los ejemplos para los enteros de 1 a 65 536. Los nueve módulos de Lean, con 21 consultas de axiomas, verifican el lema de comparación cíclico bajo hipótesis explícitas. La extensión a grupos finitos y la aplicación a clases de reunión se demuestran en el texto.

## Identificadores

| Artículo | DOI de versión | DOI de concepto |
|---|---|---|
| 1 | [10.5281/zenodo.25499827](https://doi.org/10.5281/zenodo.25499827) | [10.5281/zenodo.25499826](https://doi.org/10.5281/zenodo.25499826) |
| 2 | [10.5281/zenodo.25501036](https://doi.org/10.5281/zenodo.25501036) | [10.5281/zenodo.25501035](https://doi.org/10.5281/zenodo.25501035) |
| 3 | [10.5281/zenodo.25500472](https://doi.org/10.5281/zenodo.25500472) | [10.5281/zenodo.25500470](https://doi.org/10.5281/zenodo.25500470) |
| 4 | [10.5281/zenodo.25501296](https://doi.org/10.5281/zenodo.25501296) | [10.5281/zenodo.25501295](https://doi.org/10.5281/zenodo.25501295) |
| 5 | [10.5281/zenodo.25501594](https://doi.org/10.5281/zenodo.25501594) | [10.5281/zenodo.25501593](https://doi.org/10.5281/zenodo.25501593) |

## Cómo verificar la entrega

Se descargaron los cinco PDF y los cinco ZIP sin autenticación. Coinciden byte a byte con las copias locales. Se comprobaron las 109 huellas SHA-256 de los manifiestos internos y se reprodujeron las 145 consultas de axiomas con Lean 4.32.2. Se cuenta cada suplemento por separado, incluidas las dependencias compartidas. Las formalizaciones son parciales.

En este laboratorio se conservan las carpetas de las entregas 1 a 3. Los cinco depósitos se reunieron en `zenodo/cosecha_20261221/` del repositorio compañero `zootheorem`. Su `verificar.py` comprueba las cinco entregas. Cada carpeta contiene un PDF y un ZIP, el contenido del ZIP en `supplement/`, un recibo con las huellas de los archivos y los metadatos públicos. Las guías enlazadas contienen los comandos para repetir las pruebas. Para cotejar los tres primeros registros con los recibos y los archivos distribuidos, usar uno de estos comandos desde esta carpeta.

```bash
python3 -I -B comprobar_depositos.py
python3 -I -B comprobar_depositos.py --zenodo
```

El primero usa las copias locales. El segundo descarga de nuevo los archivos públicos sin autenticación, comprueba las huellas y coteja el contenido de los suplementos. Sirve también al clonar el repositorio si Git omite los PDF. Se puede limitar a un trabajo con `--tema plazos`, `--tema encuentros` o `--tema ganancia`. Los metadatos proporcionan la fecha, la licencia y la declaración de asistencia de OpenAI Codex. Texto y tablas bajo CC BY 4.0. Código bajo Apache 2.0.

La [selección inicial de cinco artículos](PROPUESTA.md) conserva el razonamiento y los antecedentes del corte anterior a la publicación. El borrador `reloj.tex` y el ZIP de revisión en la raíz de esta carpeta se conservan como historial. Para citar o reproducir la versión publicada del primer trabajo, usar [la entrega de plazos](plazos/supplement/README.md).
