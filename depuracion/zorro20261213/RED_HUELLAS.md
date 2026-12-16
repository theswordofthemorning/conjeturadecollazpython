# Ratón, Leonas, Cigarras y Vicuñas · Inducción por caminos de huellas

16 de diciembre de 2026 · C66, B57 y A56 · [Inducción directa](INDUCCION_HUELLAS.md) · [Distancias](DISTANCIAS_HUELLA.md) · [Ventana alta](VENTANA_RED.md) · [Evidencia](evidencia_red.txt)

## Qué se permite

Para enteros positivos, T divide por dos al par y aplica (3a+1)/2 al impar, continuando después de 1. Sean xₖ=9k+2 e yₖ=81k+20. Se eligen enteros L>k y H≥0. Los vértices son los lados xₗ e yₗ para 0≤l<L. Cada lado lleva como etiquetas los [terminales](TERMINALES_HUELLA.md#qué-se-conserva) de todas las bajadas desde sus valores a fechas 0…H, incluidas las dos puntas del plazo. Dos vértices se enlazan si comparten alguna etiqueta. La longitud cuenta enlaces entre lados.

Un lado de k **desciende** si se conecta a cualquier lado de un índice m<k. Ambos lados deben descender para cubrir k. Los índices interiores pueden ser mayores que k. Cada enlace prueba por sí mismo una reunión de órbitas. No se añade una arista entre xₗ e yₗ por compartir l. Una coincidencia de valores de partida, como yₗ=x₉ₗ₊₂, implica compartir etiquetas.

[RedHuellas.reunion](RedHuellas.lean) prueba la reunión de los extremos de un camino. En Lean se alternan incidencias entre valores de partida y etiquetas. Identificar dos apariciones de un mismo valor inicial es inocuo porque tienen el mismo conjunto no vacío de etiquetas. Si un valor inicial fuese también terminal, ya tendría esa etiqueta en la fecha cero. Las [distancias medidas](DISTANCIAS_HUELLA.md) distinguen siempre los pares de índice y lado.

## Dónde se usa la inducción

Bajo la hipótesis de llegada a 1 de ambos lados de todos los m<k, el descenso da la llegada a 1 del lado actual por transitividad. [RedHuellas.descenso y reduccion](RedHuellas.lean) lo prueban para cualesquiera funciones L y H. En particular, para probar la llegada de todos los lados basta probarla para los lados sin descenso, incluido el caso inicial k=0. La necesidad es inmediata. Se mantiene la [reducción anterior a Collatz](INDUCCION_HUELLAS.md#dos-reducciones-exactas).

Con L=k+1 se recupera exactamente la regla directa. Antes del primer vértice de índice menor sólo puede aparecer el otro lado de k, una vez eliminado cualquier bucle. El camino más corto tiene a lo sumo dos enlaces. Es el apoyo directo o el cruce interno seguido de un apoyo. La inclusión de un apoyo en la red para L>k está también en [directo](RedHuellas.lean).

Para un lado pendiente se puede minimizar el mayor índice usado en un camino hacia abajo. Al insertar por orden creciente los dos vértices de cada l, esa cantidad es el primer l en que el mínimo de la componente del lado cae por debajo de k. El mínimo de una componente sólo puede disminuir. Si no ocurre antes de L dejamos L como testigo de ausencia dentro de la búsqueda. No hace falta conceder la llegada a 1 de ningún intermediario.

## El efecto de quitar el límite de índices

Sean S(a) los terminales obtenidos únicamente por bajadas desde a. Llamamos novedad en a a la existencia de algún s en S(T(a)) que no esté en S(a). Decimos que un conjunto de etiquetas está dentro de la componente de x si x tiene un camino a cada una de ellas.

**Para dos lados fijos y cualquier H≥0, hay reunión de sus órbitas si y sólo si existe algún L finito que contiene a ambos índices y los conecta a plazo H.** En particular vale para H=0. [RedSinPlazo.equivalentes](RedSinPlazo.lean) formaliza el enunciado sin suponer la llegada a 1.

Para probarlo se sigue una órbita desde x. Hasta la fecha H todos sus terminales están dentro por definición. En un paso sin novedad todos los terminales siguientes ya estaban dentro. Si hay novedad, a es impar, z=T(a) cumple z≡2 módulo 3 y la bajada R de z a a da S(a)⊆S(z). Este conjunto común no está vacío. Según z sea 2, 5 u 8 módulo 9, uno de los números b=z, 4z o 16z es un lado izquierdo. Por divisiones entre dos su huella a plazo cero incluye todos los terminales de z. Si b<9L+2, este lado toca la componente y aporta S(z) completa.

Así, en un tramo de n pasos desde un lado admitido basta

    16 Tⁱ⁺¹(x) < 9L+2

en las fechas H≤i<n con novedad, por [altura](RedSinPlazo.lean). Si dos órbitas llegan a un mismo punto, se escoge L para cubrir ambos tramos finitos y se toma un terminal de ese punto. El sentido inverso ya vale con L fijo.

Esta equivalencia explica por qué importa el precio de los intermediarios. No da una cota para L a partir de los orígenes solos. En las mediciones fijamos L=2ʰ⁺¹ de antemano. La [ventana alta](VENTANA_RED.md) usa H≥9 para afinar el límite.
