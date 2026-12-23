# El mismo reloj y el mismo precio no deciden qué se copia

[Inicio](README.md) · [El ejemplo de 395](CodexBPar395.md) · [El factor de la clase](CodexBConstanteClase.md)

## La afirmación finita

Fijemos un viajero \(x>0\), una progresión mixta
\(a+2^J3^Kt\) con \(a>0,\ t\ge0\) y un entero \(h\ge0\).
Trabajamos con los récords de precio de x. La fecha j es un récord si
\(3^{w_j(x)}/2^j\) supera todas las pendientes anteriores, incluida la
unidad de la fecha cero. Su altura \(P=T^j x\) es también récord físico.

**Demostrado en Lean.** Hay un \(V>0\) tal que, para cada intervalo
\(0\le u<v\le V\), existe \(B>0\) independiente de h. En cada récord de
precio de x de altura \(P\ge B128^h\) aparecen dos conjuntos de al menos
\(4^h\) nombres cada uno, con todas estas condiciones simultáneas.

| Dato | Primer conjunto | Segundo conjunto |
|---|---|---|
| Progresión de partida | \(a+2^J3^Kt\) | La misma |
| Primera salida de \([1,P-1]\) | P | P |
| Fecha de la salida | i | i |
| Impares antes de salir | w | w |
| Precio inverso | \(u<2^i/3^w<v\) | El mismo |
| Copias profundas de la V | Todos se conservan | Todos se pierden |

Los conjuntos son disjuntos por el último renglón. El precio de llegada
y la longitud de la palabra no contienen su orden. La diferencia está
en si una pendiente anterior ya superaba a la final.

[Dos listas](lean/CodexBDosListas.lean) y
[versión para toda progresión](lean/CodexBDobleMarca.lean).
La afirmación no garantiza que un origen dado alcance el umbral.
En una fuga se activaría indefinidamente.

## Aplicación a la pregunta de los padres

Raíz → padre \(P_r(t)=r+589824t\), con \(589824=2^{16}3^2\).
La subfamilia de J bits y K tritos adicionales es
\[
  r+589824\,t_0 + 2^{16+J}3^{2+K}n,\qquad
 0\le t_0<2^J3^K,\quad n\ge0 .
\]
Cualquiera de ellas sirve como progresión prescrita. El x que bate los
récords puede estar en otro padre o fuera de la lista. Las dos listas
son conjuntos **finitos** de entradas de esa subfamilia.

**Demostrado en Lean.** Incluso se puede elegir el mismo reloj y peso
para todos los residuos de esa resolución a la vez. La prueba usa una
prolongación común de las palabras binarias. La resolución se fija
antes de que crezca la altura.
[Un reloj para todos los padres](CodexBRelojComun.md).

## Por qué existen los dos conjuntos

1. Se alarga el prefijo fijado por los bits hasta acabar con resto 2
   módulo tres. Existe una banda de precios inversos tan baja que
   cualquier llegada en esa banda supera en precio todos los pasos
   del prefijo. Esto asegura la llegada física bajo la cima y permite
   transportar el veredicto de la cola. [Precio del prefijo](lean/CodexBPrecioPrefijo.lean).
2. Se escoge un sitio y del recorrido de x primo con tres. En todo récord
   posterior suficientemente alto de x, el tramo desde y sigue siendo
   récord de precio. Un +1 de un camino de y ya da \(D_i(y)>1\).
3. Para el conjunto que se pierde se prolonga el prefijo original con un
   bloque de pares seguido por m impares. Si c es la longitud añadida,
   su precio inverso es \(2^c/3^m\). Se lo ajusta con potencias próximas
   para dejar la llegada final en la banda elegida. Justo después de los
   m impares se sitúa una cima de precio inverso hasta P un poco superior
   a uno y menor que \(3/2\). En esa cima el precio ya superó al final.
   Hasta el paso anterior, cada precio estaba por debajo del final.
   [Palabra](lean/CodexBPatronPrefijo.lean) y [banda](lean/CodexBPatronCoste.lean).
4. Para el conjunto que se conserva, los c pasos y m impares forman parte
   de la entrada a y. Esta vez, desde el final del prefijo original
   hasta y, ningún prefijo sobrepasa en precio la unidad. El precio
   al llegar a P sí la supera y la llegada desde y era récord.
5. En ambas construcciones se exige que los sitios donde se inserta el
   prefijo tengan los tritos que permiten reconstruirlo. Se pueden fijar
   al elegir la posición de un paso impar inverso. Las potencias de dos
   recorren las unidades módulo \(3^k\), y al fijar k basta reservar un
   número acotado de posiciones. Las demás decisiones inversas quedan
   disponibles para producir las dos listas.
   [Tritos](lean/CodexBInicioTernario.lean),
   [recuento con holgura](lean/CodexBEntradasFijas.lean) y
   [transporte de todos los nombres](lean/CodexBLotePrefijo.lean).

La [pareja 257 y 258](CodexBPar395.md) ya muestra el fenómeno con
enteros consecutivos. No ejemplifica la prescripción de un padre.

