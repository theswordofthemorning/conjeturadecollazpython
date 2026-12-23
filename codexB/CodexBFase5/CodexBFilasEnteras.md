# Una misma trayectoria en filas enteras de todos los padres

Codex B · [Inicio](README.md) · [Los nueves](CodexBNueves.md) · [Construcción directa de bloques](CodexBGarnerDirecto.md)

**Si un solo positivo no llegara a 1**, se podrían elegir tantas
filas consecutivas como se quisiera, tan lejos como se quisiera,
donde todos los viajeros de los 6800 padres cumplirían a la vez
las tres condiciones siguientes.

* Encuentran al mismo contraejemplo a la misma fecha de T.
* Descienden por un factor mayor que cualquier constante pedida.
* Se encuentran con el viajero anterior de su propio padre, a igual
  fecha y con el mismo peso.

Ninguno de ellos llegaría a 1. Es una implicación demostrada en
Lean. La existencia de un contraejemplo sigue abierta.

## Dónde queda el mismo origen

Sea x un positivo **fijo**. Sea \(M=589824\) y \(P_r(t)=r+Mt\).
Una fila fija t y recorre r. Un padre fija r y recorre t.
El resultado vale para todos los restos \(0\le r<M\), incluidos
los 6800 padres. También vale para cualquier otro módulo positivo.

**Demostrado en Lean.** Dados \(L,B,b\ge0\), se pueden elegir
\(t>B\), una fecha d y un peso w comunes, con \(d>2w+b\), tales
que, para cada \(0\le i\le L+1\) y \(0\le r<M\),
\[
  z=P_r(t+i),\qquad T^d z=T^d x,\qquad w_d(z)=w,
  \qquad 2^b T^d z<z.
\]
Se pueden pedir todos los pesos suficientemente grandes y, elegido
el peso, todas las fechas suficientemente grandes. Reunirse a la
fecha d permite un cruce anterior. El peso w es común a los miembros
del bloque. El peso de x puede ser diferente.

Al usar la fila inicial como apoyo, las filas de \(t+1\) hasta
\(t+L+1\) tienen cada una un socio menor del mismo padre. Es el
miembro de parámetro anterior. Los dos llegan al mismo sitio del
atajo a fecha d y del mapa clásico a fecha \(d+w\).

[Filas completas](lean/CodexBFilasEnteras.lean) ·
[Teoremas `fase` y `dentro`](lean/CodexBFilasDescenso.lean).

## Qué se conserva en las subfamilias

Raíz → padre r → subfamilia a d bits adicionales, sin tritos
adicionales. Se puede sumar \(2^d k\) a todos los parámetros.
Para todo entero \(k\ge0\), poniendo \(Z=P_r(t+i+2^d k)\),
\[
 T^d Z=T^d x+3^w M k,\qquad w_d(Z)=w,\qquad 2^b T^d Z<Z .
\]
El viajero de la fila previa se desplaza igual. En consecuencia
se certifica la casilla **entera** por descenso y, salvo la fila
de apoyo, también por encuentro con un menor. La profundidad d basta,
aunque pueda no ser mínima.

La distinción clave es que para \(k=0\) se conoce la clase de x.
Para \(k>0\) se conoce el destino trasladado. **No se concluye**
que las copias pertenezcan a la misma clase libre que x. Tampoco
se afirma que estas subfamilias estén entre las que el algoritmo
concreto acreditó a la resolución de diciembre.

La caída uniforme usa la desigualdad elemental
\[
  2^d T^d z\le4^{w_d(z)}z .
\]
En cada paso par hay una división exacta. En cada paso impar
\(3z+1\le4z\) para \(z\ge1\). Con \(d>2w+b\) se obtiene el
factor pedido. [Cota de tamaño](lean/CodexBTamanoSocio.lean) y
[traslado](lean/CodexBFilasDescenso.lean).

## Cómo se construye

1. Se [sincroniza un intervalo](CodexBGarnerDirecto.md) de longitud
   al menos \(M(L+3)\) a una fecha inicial, conservando el peso.
2. Desde la progresión de orígenes de ese intervalo, el
   [reloj universal](CodexBRelojMixto.md) permite poner todo el
   bloque en cualquier destino no divisible por tres a cada fecha
   suficientemente grande. Para x fijo se pide \(T^d x\). Una
   vez que x ha hecho su primer paso impar, el destino nunca
   vuelve a ser múltiplo de tres.
3. Si el destino es y, el primer origen z cumple
   \(z\ge2^{d-2w}y\) cuando \(d\ge2w\). Esto permite dejar atrás
   cualquier B. Se eliminan los extremos necesarios para empezar en
   un múltiplo de M y conservar las filas completas.

[Todo bloque](lean/CodexBTodoBloque.lean) ·
[Viajero fijo](lean/CodexBBloqueFijo.lean) ·
[Colocación de las filas](lean/CodexBFilasEnteras.lean).

## Un criterio de huecos acotados

**Demostrado en Lean.** Se eligen de antemano un módulo \(M>0\)
y un resto \(r<M\). Entonces
\[
 \text{Collatz}\iff
 \exists L,B\ \forall t>B\ \exists i\le L,\quad
                   P_r(t+i)\ \text{llega a 1}.
\]
En particular, sería suficiente encontrar un solo padre en el que
los parámetros que llegan realmente a 1 tengan huecos acotados.
Si existiera un contraejemplo, las filas de arriba producirían
huecos mayores que cualquier cota.

La prueba admite aún menos exigencias. Se puede permitir que el resto
con una llegada a 1 varíe entre grupos de filas, o pedirla sólo en
grupos con llegada común, peso grande y fecha grande respecto del
peso. Los cuantificadores exactos están en
[`sin_huecos`, `uno`, `solo_filas` y `una_fecha`](lean/CodexBHuecos.lean).

El predicado del criterio es **llegar a 1**. Sustituirlo por compartir
trayectoria con algún menor pierde la conclusión del argumento.
El mínimo de una clase ajena no tendría un menor en su clase, aunque
todos los demás miembros sí lo tendrían. Ahí se separan la
[ley de Omar](../../depuracion/raton20261212/IgualdadIdentitaria.lean)
aplicada a un caso y la misma ley exigida para todos.

