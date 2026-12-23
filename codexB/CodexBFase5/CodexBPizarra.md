# Las V de Omar y la simplificación de la pizarra

Codex B · 21 de diciembre de 2026 · [Inicio](README.md) · [Relaciones](CodexBRelaciones.md) · [Verificación](CodexBPruebas.md)

**Hay una forma reducida exacta para comparar dos progresiones con un
plazo común.** Ese plazo puede ser enorme y las fechas de los viajeros
pueden cambiar con el parámetro. La prueba es para el mismo parámetro
en ambas progresiones. La cuestión con plazos sin cota sigue abierta
en general.

## En la pizarra

En \(12/18\) se tacha el factor común 6 y se conserva el valor de la
fracción. En Collatz se pueden tachar pasos iniciales y conservar la
pregunta de si los dos recorridos se juntan.

Usamos el atajo \(T\), que divide por dos en par y da \((3x+1)/2\) en
impar. El mapa clásico \(C\) deja la división de después de un impar
para el paso siguiente. Ambos continúan tras llegar a 1.

| Viajeros | Primer paso de T | Segundo | Forma reducida |
|---|---|---|---|
| \(8n+4\) | \(4n+2\) | \(2n+1\) | \(3n+2\) |
| \(8n+5\) | \(12n+8\) | \(6n+4\) | \(3n+2\) |

La regla es tomar el siguiente paso mientras el coeficiente de \(n\)
sea par. En cada paso la paridad del número completo está determinada
por el término constante. Cuando el coeficiente es impar, la paridad
ya depende de \(n\). Ahí se detiene la simplificación.

En el reloj clásico las dos trayectorias ya se han reunido en
\(6n+4\). Para \(n=24\) son 196 y 197 con V en 148. La forma reducida
vale 74. Conviene distinguir el primer lugar compartido del resultado
de simplificar todas las potencias de dos disponibles.

## También entre parejas de parejas

Para todo \(n\ge0\), sumar \(512n\) a 196, 197, 204 y 205. Las dos
parejas alcanzan en tres pasos clásicos las V \(384n+148\) y
\(384n+154\). Ambas V tardan ocho pasos más en reunirse en \(54n+22\).
Las siete progresiones tienen la forma reducida **\(27n+11\)**. Para
el primer grupo se puede seguir una sola trayectoria desde 22 y
descartar 197, 204 y 205 como mínimos. El mismo argumento vale en
cada fila.

[Pasos y primeras uniones](cruces/CodexBParejaDeCadaV.lean) ·
[Las siete reducciones y otro ejemplo con seis padres](cruces/CodexBReduccionClasica.lean).

## Teorema de forma reducida

Sean \(x,y\ge0\) y dos pasos positivos \(2^d a,2^e b\), con \(a,b\)
impares. Sea \(w_j(x)\) el número de impares de las primeras \(j\)
entradas en T. Para \(X(n)=x+2^d a n\) escribir

\[
 R(X)=(T^d x,\;3^{w_d(x)}a).
\]

Es un par de enteros, el término constante y el paso de lo que queda.
Para \(Y(n)=y+2^e b n\) se usa la misma regla. **Son equivalentes**
las cuatro afirmaciones siguientes.

1. \(R(X)=R(Y)\).
2. Para todo \(n\), \(T^d X(n)=T^e Y(n)\).
3. Hay un plazo finito D tal que para cada \(n\) existen \(i,j\le D\)
   con \(T^i X(n)=T^jY(n)\). También vale sustituyendo T por C y
   permitiendo que cambie D.
4. Hay un plazo D tal que en **cada** progresión de parámetros
   \(r+kn\), con \(k>0\), existe al menos un parámetro con reunión
   dentro del plazo en T.

En particular, si las formas reducidas difieren, para **cada** plazo
queda al menos una subfamilia de índices que no se reúne dentro de él.
Se puede tomar una cola de un resto módulo \(2^{D+\max(d,e)}\) para T.
Los índices que se pierden pueden cambiar con D.

**Demostrado en Lean.** [Citas en rectas impares](cruces/CodexBPendientesImpares.lean)
· [Progresión que separa](cruces/CodexBSeparacionImpar.lean)
· [Equivalencias](cruces/CodexBFormaReducida.lean)
· [Traslado al mapa clásico](cruces/CodexBReduccionClasica.lean).

### Por qué funciona la vuelta

La fórmula de elevación demuestra la implicación hacia delante. Si dos
viajeros se encuentran dentro de D, se les puede hacer avanzar \(d+e\)
pasos más. Sus formas reducidas se reunirán en un plazo a lo sumo
\(D+\max(d,e)\). Basta distinguir dos expresiones \(u+an,v+bn\) con
coeficientes impares \(a\le b\). Llamemos H al plazo nuevo.

Elegimos \(r\bmod 2^H\) para que \(u+ar\) sea divisible por \(2^H\).
En \(r+2^H t\) la primera expresión tiene sus H primeras entradas
pares. Si hubiese infinitas reuniones en ese resto dentro del plazo,
alguna pareja de fechas \(i,j\le H\) se usaría infinitas veces. Las dos
expresiones tras esos pasos son afines en \(t\). Por tanto coinciden
en término constante y pendiente. Si p es el peso del segundo recorrido,
la igualdad de pendientes es

\[
       2^{H-i}a=2^{H-j}3^p b .
\]

Por paridad se obtiene \(i=j\). La elección \(a\le b\) obliga a \(p=0\)
y \(a=b\). Ambas ramas sólo dividieron y también \(u=v\). Si eran
distintas, al quitar las finitas reuniones del resto queda la cola
prometida. La misma idea explica por qué permitir un reloj por miembro,
con un plazo común, no amplía la clase de igualdades.

## Lo que esto permite tachar

Si dos progresiones coinciden en su forma reducida y una da un viajero
positivo estrictamente menor para cada parámetro, se descarta la mayor
como posible mínimo de su clase. Sigue pendiente el menor. Para
decidir si un punto concreto llega a 1, basta continuar una vez desde
el destino común de su fila. La reducción tampoco identifica sin más
el destino de una fila con el de la siguiente.

* [Seis subfamilias y cinco descartes](CodexBSeisSubfamilias.md).
* [Qué falla para un padre completo y qué recupera GAO](CodexBFilasGao.md).
* [Una V común, un grupo grande y un vórtice obligatorio](CodexBUnirUves.md).

### Un límite lógico

Las parejas \(2n+1,2n+2\) se reúnen todas con fechas libres sin límite
si y sólo si vale Collatz. En efecto, identificando clases se tendría
\(2n+1\sim 2n+2\sim n+1\), y se reduce cada impar mayor que 1 a un
positivo menor. A la inversa, si todos llegan a 1, todas las parejas
se reúnen. Las formas reducidas respectivas son \(3n+2\) y \(n+1\).
Luego **ningún plazo finito** da todas esas reuniones, independientemente
de la respuesta a Collatz. Esta distinción evita confundir la
imposibilidad de un método uniforme con la existencia de un contraejemplo.
