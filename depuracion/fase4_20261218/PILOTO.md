# 212383 desde los seis niveles

[Modo Berserker](../../FASE_4_NIVELES_DE_ABSTRACCION.md) · [Pruebas](SEGUNDA.md) · [Recuento](DESCUENTO.md) · [Planilla](tandas.json)

Una uve significa que dos caminos pasan por el mismo número, cada uno
a su hora. Si uno empezó más abajo, el otro queda descartado como
mínimo de un árbol ajeno. En toda la ficha \(T\) divide un par por dos
y lleva un impar a \((3x+1)/2\), incluso tras visitar 1.

## 0 · Cajón

A las tres canciones, 212383 está en 716795 y repite los movimientos
de −5 durante doce canciones. Su vecino 212382 empieza a copiar a −1
en la séptima y lo sigue ocho. En la canción 15 **los dos abandonan
el disfraz**. Uno está en 1148170 y el otro en 3444524. Siguen
separados. [Cada paso](evidencia/01.txt).

## 1 · Casa

Tomar \(n=212383+589824t\) y \(Q=175+486t\). Al sumar cinco al
primer bailarín y uno al segundo en la salida se obtiene
\(3^8Q\) y \(3^9Q\). Una canción más tarde \(X=T^{16}n\) y el vecino
está en \(3X+7\). Nuestro problema se puede seguir con un solo dato \(X\).

Cuando \(t=211\), bailan un segundo tramo imitando dos posiciones
de −5 y se reúnen en el paso 26, en 239898125, antes de que \(n\)
baje. La primera imitación venía de [BailesFijos](../zorro20261213/cruce20261218/lean/BailesFijos.lean).
La segunda da [una regla de reunión](SEGUNDA.md#segunda-imitación).

## 2 · Barrio

Cinco padres salen juntos a los 15 pasos. Sus restos son 15775,
146847, 212383, 343455 y 540063. En cada uno hay nueve progresiones
completas de la segunda imitación con una uve garantizada. Con cero
vueltas, en el piloto entran **todos los \(t=19+64i\)**. Las fechas
de la uve pueden variar tanto como se quiera.

## 3 · Ciudad

Entre los 6800 hay 1310 casas con el patrón de salida sincronizada.
En 270 el vecino empieza a discrepar en la primera lectura. Quedan
1040 con dos imitaciones de longitud positiva. El [descuento](DESCUENTO.md)
conserva el origen, sus cifras y el lado que realmente elige. El avance
de las nueve progresiones se concentra en seis de ellas. **Se mantienen
los 6800 padres abiertos.**

## 4 · Planeta

Las entradas exactas que siguen indefinidamente la primera escena,
con la restricción \(n\equiv3\bmod4\), son −5 y −59/27. Esta última
tiene sentido al leer restos módulo potencias de dos porque 27 es impar.
A cada cifra nueva uno de los dos hijos continúa y el otro sale. Ningún
positivo es una de esas dos entradas. El positivo que sale puede
**cambiar de disfraz**. Eso es lo que hace el propio piloto.

<a name="5-especie"></a>

## 5 · Especie

En el mapa \(3x-1\) la vuelta positiva es
\(5\to7\to10\to5\). Al reflejar los signos corresponde a
\(−5\to−7\to−10\to−5\) en \(3x+1\). En el mapa \(5x+1\),
\(13\to33\to83\to208\to104\to52\to26\to13\).
Los tres mapas incluyen la mitad inmediata en cada impar.

**Una rata que da vueltas tiene que volver al mismo entero positivo.**
Para los mismos pasos e impares, con el ritmo del 5 un positivo de
nuestro mapa acaba más abajo. Con el ritmo del 3 menos uno acaba más
arriba. Lo prueba [EntreMapas](lean/EntreMapas.lean). En particular,
copiar exactamente la palabra de 13 exigiría empezar en \(19/101\).

Una vuelta propia podría usar otro ritmo. Una fuga ni siquiera tendría
que repetir una vuelta. Ésas son las dos posibilidades que sigue
faltando descartar. [Condición exacta de una vuelta](ESPECIE.md).

## Qué cambia en el salón

El cantinero puede apuntar **quién reemplaza a quién**. Al noveno
giro el tercer bailarín ya empieza demasiado arriba para apoyarse en él.
Hay, sin embargo, un bailarín pequeño que visita su vecino. Si los dos
vecinos se encuentran, el original tiene una uve con ese pequeño.
[Relevo](lean/Relevo.lean) demuestra esta implicación aunque la primera
espera sea inmensa. Queda pendiente garantizar suficientes encuentros.
