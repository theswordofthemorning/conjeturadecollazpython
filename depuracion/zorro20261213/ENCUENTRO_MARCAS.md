# Ratón, Leonas, Cigarras y Vicuñas · La última marca y el primer descenso

16 de diciembre de 2026 · C100, B91 y A90 · [Flechas](GRAFO_TERMINALES.md) · [Control de alturas](CONTROL_ALTURAS.md) · [Evidencia](evidencia_persistencia.txt)

Con T positivo prolongado tras 1, fijar el selector e de una hoja por valor. Usamos la misma elección en todas las redes L,H de los dos lados. En el grafo sin límites, cada terminal s>1 tiene índice n definido por F(s)=36n+27. La marca es c=24n+17 y el sucesor es e(18n+13). La flecha se activa si algún lado admitido toca c por bajadas desde una fecha 0…H. Se permiten fecha y ruta cero. Cada marca queda activa al aumentar ambos límites.

## Dos prefijos sin suponer llegada

Para lados admitidos x e y, **hay conexión si y sólo si desde e(x) y e(y) se puede avanzar por sendos prefijos de flechas activas hasta el mismo terminal**. Se admiten prefijos vacíos y ciclos. Para un origen fijo, la propiedad de tener un futuro común con él se conserva a través de cada flecha b→c. Si el encuentro era en b, prolongar hasta c. Si era posterior, el primer paso desde b tenía que ser ese mismo c por unicidad del sucesor. La vuelta añade la flecha al principio. La equivalencia con la red y la concatenación certifican ambas direcciones.

Así, para v<2L hay descenso exactamente cuando existe un elegido u<v con esos dos prefijos. Se conservan v, u y el terminal común. El camino intermedio puede subir. La [prueba formal](EncuentroMarcas.lean) no necesita conocer el resto de ninguna cadena.

Para límites crecientes L(g),H(g) que terminan admitiendo cualquier lado, cada marca tiene un coste, la primera altura donde está activa. Existe si L(g) crece sin cota, pues c≡2 módulo 3 y uno de c,4c,16c es izquierdo. En un par de prefijos basta el máximo de los costes y las dos admisiones. El primer descenso es el menor de esos máximos entre todos los elegidos menores y encuentros posibles, si existen. No se da por hecha la existencia de tales prefijos.

## Caso de la componente de uno

Si la cadena completa desde e(x) termina en 1, la lista de marcas queda fija. El 1 carece de sucesor. Por [CadenaMarcas](CadenaMarcas.lean) la conexión con 1 equivale exactamente a que todas las marcas estén activas. Por tanto su primera altura es el máximo de sus costes y la admisión. La última en activarse puede estar en medio de la lista y ser menor que la marca máxima. Para L≥1 el código cero está en esa componente porque x₀=2 baja a 1.

El primer descenso puede ser anterior. Si a la altura anterior a la conexión con 1 todos los elegidos inferiores ya están unidos a 1, el descenso tampoco era posible allí. Por monotonía ésa es la primera altura de descenso, tomando como referencia el primer enlace con 1. [ultimo](EncuentroMarcas.lean) prueba la exclusión.

La [terminación de la cadena](SALIDA_TERMINAL.md#otra-reducción-de-collatz) equivale a la llegada del origen. Por ello el número total de marcas que faltan es un diagnóstico para cadenas finitas comprobadas. En una prueba general sólo se puede usar un prefijo construido o justificar que el cálculo termina.
