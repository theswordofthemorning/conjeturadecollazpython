# Ratón, Leonas, Cigarras y Vicuñas · Decidir la conexión con dos órbitas cortas

17 de diciembre de 2026 · C124, B115 y A114 · [Detector](DETECTOR_TECHO.md) · [Longitud](LONGITUD_ACOTADA.md) · [Evidencia](evidencia_red_finita.txt)

**Para decidir la conexión de dos positivos bajo M por P, D, R, V e inversas bastan O(M^α) pasos de T desde cada uno, con α≈0,954434003.** Se incluyen 1 y M. No se presupone llegada a 1. Se cuentan pasos de T y no operaciones de bits. T(a)=a/2 en los pares y (3a+1)/2 en los impares, prolongado tras 1.

## Uso local

    python3 -B red_finita.py --techo 16 --origen 7 --destino 15
    python3 -B red_finita.py --techo 16 --origen 7 --destino 1
    python3 -B red_finita.py --techo 17 --origen 7 --destino 1

El [programa](red_finita.py) etiqueta cada origen por el índice de la primera fuente cerrada detectada, o por el mínimo del ciclo al repetirse un valor. Hay conexión exactamente cuando coinciden tipo y valor de ambas etiquetas. En los ejemplos se obtiene sí, no y sí. Para 7 y 15 bajo 16 la fuente común tiene índice cero, con visitas a 20 en las fechas 5 y 6. La memoria del programa crece con el número de valores examinados.

## Plazos

El plazo inicial por bloques que se demuestra debajo se conserva en la función `plazos`. La búsqueda usa ahora la [cota binomial](LONGITUD_BINOMIAL.md) calculada por `plazos_binomiales`. Al detenerse en cuanto aparece un evento o repetición, se aplica también la [mejora por prefijos](LONGITUD_PREFIJOS.md), de orden O(M^β/(log M)^(3/2)) con β≈0,94995552718833.

## Plazo inicial suficiente

Elegir el menor k≥0 con 9(M+1)≤2·2^(8k) y poner h=8k. Tomar L(k) de [Longitud acotada](LONGITUD_ACOTADA.md) y J=L(k)+h. Un evento en la fecha i es un valor 36n+26 o 108n+80 con 24n+17>M. Registra la visita a 27n+20 dos pasos después. Se examinan las fechas 0,…,J inclusive.

- Si hay primera visita exterior desde la fecha 2, se registra un evento a más tardar en J. La propia visita ocurre a más tardar en J+2.
- En ausencia de evento se repite un valor a más tardar en L(k).

En efecto, si no hay evento hasta J, todo par y observado hasta J satisface 2(y+1)≤9(M+1) por la versión local de [PicoOrdinario.parHasta](PicoOrdinario.lean). Los valores hasta L(k) son menores que N=2ʰ. Para probarlo por inducción, si el valor actual es par, el siguiente disminuye. Si es impar y menor que N, la racha termina tras a lo sumo h pasos porque su longitud es ν₂(y+1). El par final cae dentro del tramo controlado y domina al siguiente valor. La cota inicial x≤M inicia la inducción.

Los L(k)+1 valores hasta L(k) no pueden ser distintos. Una repetición antes del primer evento impediría ese primer evento por determinismo. [PlazoMarca](PlazoMarca.lean) prueba ambos casos y la equivalencia entre ausencia global y ausencia hasta J. Como N<256·9(M+1)/2 para el k mínimo, J=O(M^α) por cálculo escrito.

## Conexión

Con marca, las fuentes deben coincidir. Sin marca, basta y es necesario que ambas órbitas se encuentren, por el [detector](DETECTOR_TECHO.md). El retorno permite reducir cualquier fecha posterior a una fecha a lo sumo L(k), así que también el encuentro se puede comprobar en ese plazo. [RedFinita](RedFinita.lean) prueba la equivalencia para dos vértices y para el destino 1. El programa interrumpe la búsqueda al primer evento o repetición. Tras una repetición, las órbitas se encuentran si y sólo si comparten el mínimo periódico. Esta última implementación en Python se contrasta por separado.

## Verificación

    python3 -B control_red_finita.py --techos 1 7 13 16 17 55 56 1024 16384 65536 --escalas 128

El [control](control_red_finita.py) compara particiones completas mediante correspondencias en los dos sentidos entre etiquetas y representantes de las uniones de las cuatro bajadas. Para 65536 coinciden las 2732 componentes y la mayor fecha de visita o repetición observada es 164. Esto cubre las consultas posibles por igualdad de particiones, sin enumerar los 4294967296 pares. También se verifican 384 bordes de las escalas. Son mediciones finitas.
