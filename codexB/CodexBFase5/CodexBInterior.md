# Todos alrededor de n pueden coincidir y dejar fuera a su V

Codex B · 21 de diciembre de 2026 · [Mapa](CodexBRelaciones.md) · [Inicio](README.md)

**Si Collatz fuera falsa**, elige el tamaño que quieras, por ejemplo
un millón a cada lado. Tendrían que existir centros n con estas dos
propiedades simultáneas.

* Todos los enteros entre \(n-1000000\) y \(n+1000000\) llegan a 1.
* El impar \(2n+1\) jamás llega a 1. Tampoco su primera V, \(V_n=6n+4\).

También tendría que ocurrir lo contrario. En otra franja igual de
grande ninguno llegaría a 1 y la V del centro sí llegaría. Esto vale
para cada radio fijo. El centro puede cambiar con el radio.

**Consecuencia para la investigación.** Bastaría encontrar un radio
fijo R para el cual la llegada a 1 de todos los vecinos de n, incluido
él, garantizara la llegada de \(V_n\), incluso con excepciones de suma
armónica finita. El argumento identifica una obligación de cualquier
posible contraejemplo. Sigue abierta la existencia de tal radio.

## El mismo viajero en toda la franja

Sea \(m>0\) fijo y sea \(P(x)\) la afirmación de que x se encuentra
con m. Se admite una fecha distinta para cada uno. Supóngase que
existe \(y>0\) que nunca se encuentra con m.

**Demostrado en Lean.** Para cada \(R\ge0\) y cada una de las dos
opciones \(Q=P,\ Q=\neg P\), el conjunto

\[
 E_R(Q)=\{n>R:\ (\forall z\in[n-R,n+R],\ Q(z))\ \land\ \neg Q(2n+1)\}
\]

cumple \(\sum_{n\in E_R(Q)}1/(n+1)=\infty\).
[Teorema `ambos`](cruces/CodexBInterior.lean) ·
[Identidad con la V, `vertice`](cruces/CodexBImparEntreDos.lean).

Para \(Q=P\) todos los enteros de la franja pertenecen a una misma
clase concreta. Para \(Q=\neg P\) se sabe que la evitan todos.
En ese segundo caso podrían pertenecer a clases distintas. Podemos
intercambiar m e y para exigir la clase de y en toda una franja.

## La prueba

1. Llamemos \(G(n)\) a que \(n>K\) y se cumpla Q en toda la franja de
   radio \(K=2R+2\) alrededor de n. Por [las filas de Garner](CodexBRepeticionV.md),
   existe una progresión entera de centros donde todos los números
   de la franja llegan juntos al mismo sitio. A lo largo de esa
   progresión \(G(n)\) equivale a \(Q(n)\). El sitio puede cambiar de
   una franja a otra. [`muestras` y `exacta`](cruces/CodexBInterior.lean).
2. Por [la variación en progresiones](cruces/CodexBFronteraProgresion.lean),
   G cambia entre vecinos de esa progresión con suma armónica infinita.
   Por tanto también es infinita la suma de las **pérdidas** donde G
   es verdad en n y es falso en \(2n\) o \(2n+1\).
3. En una pérdida hay un z en la franja del hijo que incumple Q.
   Es imposible que sea par. Su mitad estaría en la franja de n y
   el paso par conserva la clase. Luego \(z=2t+1\) y
   \(|t-n|\le R+1\). Alrededor de t queda todavía una franja completa
   de radio R, contenida en la original. Así \(t\in E_R(Q)\).
4. Una distancia acotada sólo permite un número acotado de repeticiones
   y cambia el peso por un factor acotado. Si la suma de esos t fuera
   finita, también lo sería la de las pérdidas. Contradicción.

**Por qué basta el sentido de pérdida en el paso 2.** Si las pérdidas
tuvieran suma finita también la tendrían las ganancias. Para cualquier
indicador g se compara el número de hijos con valor uno con dos veces el
del origen. Al sumar con peso \(1/(n+1)\) hasta N, el exceso sólo puede
provenir de las pérdidas y del último intervalo entre N y 2N. Éste
añade a lo sumo dos unidades a la cota. Quedaría finita la variación
de g entre cada hijo y su origen. Al copiar desde \(\lfloor n/2\rfloor\)
se obtendría variación finita entre vecinos y por suma de desplazamientos
también a lo largo de toda progresión fija. Eso contradice el paso 1.

[Balance](cruces/CodexBBalanceDoble.lean) · [Pérdida y recuperación](cruces/CodexBPerdida.lean)
· [Contracción](cruces/CodexBPliegue.lean) ·
[Dependencia de la ley de reunión de Banthia](CodexBFronteras.md).

## Una segunda prueba para los tres consecutivos

Las clases de \(2n,2n+1,2n+2\) son las de \(n,V_n,n+1\).
Si los extremos son del color de m y el centro es de otro,
se rompe una pareja de dos miembros de la clase. Si una pareja
de extremos mixtos tiene el centro en la clase, se crea una.

El balance anterior aplicado a \(g(n)=P(n)P(n+1)\), en indicadores,
impide crear parejas con suma infinita sin romperlas también con
suma infinita. La igualdad \(8k+4\sim8k+5\) obliga a que una subida
de color entre n y \(2n+1\) cree una pareja en alguno de los índices
\(n,2n+1,4n+2\). Al intercambiar colores se obtiene el otro sentido.

[Prueba directa `ambos`](cruces/CodexBAislados.lean) ·
[Los dos criterios `dos_si` y `dos_no`](cruces/CodexBImparEntreDos.lean).
La tabla de los tres viajeros puede leerse desde la raíz, sin cortar
ningún padre adicional.

## Cruce con los dos relojes de la fase 4

**Prueba escrita.** A radio fijo se pueden exigir además los acuerdos
de los relojes físico y de precio en toda la franja y en \(2n+1,V_n\).
Por [F4-360](../../depuracion/fase4_20261218/PRIMER_PRECIO.md#f4-360-lo-que-pueden-costar-todos-los-desacuerdos)
los desacuerdos tienen suma armónica finita. Cada una de estas listas
es una traslación o una progresión afín de pendiente positiva. Quitar
sus excepciones, un número finito de listas para cada R, deja una
suma divergente. Esto tampoco hace coincidir las horas de viajeros
distintos.
