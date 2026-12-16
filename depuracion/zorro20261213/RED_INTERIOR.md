# Ratón, Leonas, Cigarras y Vicuñas · La red de regresos interiores

16 de diciembre de 2026 · C95, B86 y A85 · [Escala](ESCALA_TOTAL.md) · [Plazo](PLAZO_TOTAL.md) · [Salidas](SALIDA_INTERIOR.md)

Para T, L y H como en la [red de huellas](RED_HUELLAS.md), un lado es un valor xₖ o yₖ con k<L. Se admiten ambos tipos, incluidos los omitidos por la elección. Dos códigos del mismo valor comparten todas sus incidencias y se conservan al calcular mínimos. Una fibra agrupa los lados cuyo primer destino en la clase 2 módulo 9 es el mismo xⱼ. El regreso es interior cuando xⱼ está admitido, es decir, j<L o bien j≡2 módulo 9 con ⌊j/9⌋<L.

## Un representante por fibra

En una fibra no vacía los conjuntos S(H,x) forman una cadena finita. Tomar el mayor por inclusión y, entre los iguales, el menor valor inicial. [MaximoFibra](MaximoFibra.lean) prueba existencia y unicidad usando la cota de los orígenes. También sirve maximizar el rango para encontrar el conjunto mayor, aunque después se debe desempatar por valor entre todos los conjuntos iguales.

A cualquier plazo basta el prefijo del representante z y una hoja inicial f(x) por lado. Una incidencia de x con s se recupera por x, f(x), z, s, pues f(x) y s pertenecen a S(H,z). Todas las incidencias retenidas son originales. [RedFibraTotal](RedFibraTotal.lean) prueba la equivalencia de relaciones.

## Un enlace por regreso interior

Para h≥13, L=2^(h+1) y H≥⌊6h/5⌋ el [umbral de contacto](PLAZO_TOTAL.md) garantiza S(8j+1)⊆S(H,xₗ) si el primer regreso de xₗ es xⱼ. Ambos lados contienen cualquier hoja de 6j+1. Se llega a este valor por D desde 8j+1 o por igualdad si j=0, y por R desde xⱼ. Si xⱼ está admitido, existe el enlace en la red.

Además **S(t,xₗ)=S(xₗ)∪S(xⱼ)** para la fecha efectiva t del primer regreso. En la fórmula de reinicio basta repartir S(8j+1). La rama D queda en S(xⱼ). V es imposible porque el fin de racha de 8j+1 es 12j+3. R sólo aparece para j=3n+2, conduce a 16n+11 y su hoja ya pertenece al nivel cero del origen. La inclusión inversa viene de las fechas extremas. Véase [PasoInterior](PasoInterior.lean).

## Sustitución simultánea

Con los mismos límites conservar únicamente

1. todas las incidencias de fecha cero de cada lado,
2. el enlace directo de cada lado con su destino interior,
3. el prefijo completo de un representante por destino exterior.

Cada relación conservada se realiza en la original. Para reconstruir una incidencia original con fecha testigo i, si el destino es exterior se usa el representante. Para un destino interior e i≤t basta una hoja de los extremos. Si i>t se cruza el enlace y se repite desde el destino con fecha i−t. Como t>0 la inducción termina incluso si se repite un índice.

[RedInterior](RedInterior.lean) demuestra la equivalencia sobre todos los vértices. Se preservan las componentes, sus mínimos elegidos y los apoyos inferiores. Reducir el trabajo de representación deja intactas las obligaciones de llegada. Véanse el [contraste finito](CONTROL_FIBRA_TOTAL.md) y la [auditoría de Lean](evidencia_fibra_total.txt).
