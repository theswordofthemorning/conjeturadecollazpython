# Fase 3 del Zorro · Primera conexión a un menor

Omar Javier Said Duran, *Two rotations and the first connection to a smaller integer in a Collatz graph*, preprint en inglés, 17 de diciembre de 2026, versión 1. [Zenodo](https://zenodo.org/records/25330581) · [DOI de esta versión](https://doi.org/10.5281/zenodo.25330581) · [DOI de concepto](https://doi.org/10.5281/zenodo.25330580).

[PDF](said-duran-2026-two-rotations.pdf) · [Suplemento](said-duran-2026-two-rotations-supplement.zip) · [Fuente LaTeX](supplement/two-rotations.tex) · [Reproducción](supplement/README.md) · [Metadatos](metadatos.json) · [Huellas y descargas](deposito.json).

## Qué se cuenta

Se itera T sobre enteros positivos, con T(x)=x/2 en pares y T(x)=(3x+1)/2 en impares. Se permite seguir después de 1 y los tiempos de encuentro pueden diferir. En el grafo no dirigido de las cuatro reducciones P, D, R y V, un terminal m>1 carece de vecino menor. H(m) es el mínimo techo de los vértices de un camino que lo conecta con un entero menor, o infinito si no existe. El techo no limita los iterados internos que justifican las aristas.

* Entre los terminales hasta X, el límite de la proporción con H(m)<2m está entre 0,53509966739368 y 0,53509966739369. El peso por activación, con techo 24n+17, es distinto y suma aproximadamente 0,73161562974 por debajo de dos.
* Al conservar también los valores infinitos, la mediana de H(m)/m es 27/16 + 345/(112X) + O(log X/X²). El límite de la fracción a lo sumo 27/16 difiere de la masa acumulada de la ley límite en ese punto.
* El error uniforme para el conteo R(Y,X) es a lo sumo 12(1+⌊log₂ Y⌋)³ para Y≥2 y X≥0 enteros. La fórmula para el número de componentes distingue los cierres redundantes.

Las pruebas globales son escritas. Queda abierta la finitud de H para **cada** terminal, equivalente aquí a Collatz. El artículo cita el criterio de descenso por encuentro en el Lean de [Principia](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5). La pregunta de esta publicación es cuánto debe crecer el techo del grafo.

## Procedencia y controles del 17 de diciembre

El corte integrado `e2086af` conserva el trabajo sobre el precio del Zorro de `56ab550`. Se usaron [precio mínimo](../../depuracion/zorro20261213/PRECIO_MINIMO.md), [rango y mediana](../../depuracion/zorro20261213/RANGO_PRECIO.md), [recorridos](../../depuracion/zorro20261213/PRECIO_MITAD.md), [rotaciones](../../depuracion/zorro20261213/GIROS_MITAD.md) y [error uniforme](../../depuracion/zorro20261213/MARGEN_GIRO.md). Las tres últimas fichas corresponden a C231–C233, B222–B224 y A221–A223 en la numeración integrada. Las tres fichas se incorporaron después del depósito al [registro de afirmaciones](../../depuracion/coherencia20260913/registro.json).

* Se prepararon las dependencias de `MargenGiro`, `RangoPrecio` y `CierreTecho` con [preparar_relevo.py](../../depuracion/zorro20261213/preparar_relevo.py). En una compilación limpia de 322 módulos con Lean 4.32.2, [1.094 consultas](supplement/lean-output.txt) usan un subconjunto de propext, Classical.choice y Quot.sound. Las otras 67 no requieren axiomas. La sección 7 identifica los 14 resultados locales destacados.
* [Python](supplement/check.py) comparó ambas ramas con el grafo completo en las 200.000 activaciones hasta 4.800.000. Hubo 146.322 pérdidas por debajo de dos y ningún cierre redundante en ese rango. Se cotejaron 706 puestos para X=16.384. El ZIP extraído reprodujo la [salida](supplement/python-output.txt) y pasó la verificación de [SHA-256](supplement/SHA256SUMS.txt).
* PDF de diez páginas compilado con Tectonic 0.17.0. Ambas descargas públicas coincidieron byte a byte con los archivos locales. DataCite registró los dos DOI como `findable` y ambos resolvieron al registro 25330581 al publicar. Texto y tablas bajo CC BY 4.0. Código Lean y Python bajo Apache 2.0.
