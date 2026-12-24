# Avocetas · Qué exigiría una inversión de pendientes

Codex B · R1619–1622 · [Las dos preguntas](CodexBAvocetasPendientesDeLosDosRelojes.md)
· [Coste por bloques](CodexBAvocetasCostePorBloques.md).

Se usa el atajo \(T\), los tiempos propios y del rival desde cero y
\(w_d(a)\) para el número de impares del origen \(a\) antes de la
fecha \(d\). Sean \(\lambda_d(a)=3^{w_d(a)}/2^d\) y
\(S_d(a)=T^d a/\lambda_d(a)-a\).

Para un entero \(n\), [R1619](cruces/CodexBAvocetasElEncuentroQueInvierteLasDosPendientes.lean) llama `Vuelco H n` a la existencia de
un encuentro con todas estas condiciones.
\[
 d,k\le H,\quad a\le n\le b,\quad T^d a=T^k b,\quad
 \lambda_d(a)<\lambda_k(b),\quad
 \forall j<d,\ \lambda_j(a)\ge1.
\]
Se permite \(a=b=n\). Una repetición del mismo origen entra en la
definición sólo si cumple también las condiciones de las pendientes.

## Por qué buscar estas reuniones

[R1620](cruces/CodexBAvocetasLocalizarUnVuelcoCuandoFallaElAcuerdo.lean) prueba que **todo fallo del acuerdo en un cuadrado requiere
al menos uno de esos encuentros**. Puede aparecer durante el
camino hacia los dos testigos.

* Si faltase encuentro real, los valores propios anteriores no
  pueden bajar de \(n\). El primer cruce de pendiente por debajo
  de uno daría un vuelco con reloj rival cero. Si no hay ese
  cruce y sí se gana por pendiente desde \(b\ge n\), la llegada
  misma da el vuelco.
* Si hay encuentro real, se elige una esquina. El socio \(a<n\)
  no puede estar por debajo de \(n\) en una fecha estrictamente
  intermedia, pues habría un socio más rápido. En ausencia de
  vuelco sus prefijos previos son firmes por el mismo argumento.
  Si el origen \(n\) tuviera pendiente mayor que el socio, habría
  un vuelco. En empate gana el socio porque es menor.

La implicación permite descartar fallos. Detectar un vuelco por sí
solo no implica que hayan cambiado las respuestas del rectángulo.

## El coste del espacio entre los dos orígenes

Tómese un entero \(q>0\) que separe las pendientes, es decir,
\((q+1)\lambda_d(a)\le q\lambda_k(b)\). Para el encuentro descrito,
\[
 (q+1)b\le q(a+S_d(a)),\qquad
 b+q(b-a)\le q S_d(a).
\]
En efecto, el destino común es al menos \(\lambda_k(b)b\).
[R1621](cruces/CodexBAvocetasElPrecioDeLaSeparacionEntreLosDosOrigenes.lean) y [R1618](cruces/CodexBAvocetasMenosDeSetecientosCincuentaYNuevePorCadaCincoMil.lean) dan la condición estricta
\[
 5000\,[b+q(b-a)]<q(759d+7500).
\]
Cuenta tanto la distancia entre orígenes como el valor del de arriba.

Para \(Q_H=\max(q_H,t_H)\) de [R1590](cruces/CodexBAvocetasCompararDosRelojesEnCualquierOrden.lean), se puede tomar \(q=Q_H\).
Por tanto, en el [salto del cuadrado](CodexBAvocetasSaltoDelCuadrado.md)
el tramo sólo necesita llegar hasta
\[
 B'_H=\left\lfloor\frac{Q_H(759H+7500)-1}{5000}\right\rfloor .
\]
[R1622](cruces/CodexBAvocetasElBordeReducidoDeLasDosPreguntas.lean) lo demuestra para todo \(H\). Se resta uno en el numerador
entero por la desigualdad estricta. En los lados pequeños se puede
usar también el borde \(B_H=\lfloor Q_HH/3\rfloor\) y elegir el menor.
En 301 993 pasos se pasa de 27 960 625 891 a 12 733 685 672, pero
el lado siguiente todavía necesita 710 679 967 604. El primer
salto del [mapa de 36 bits](CodexBAvocetasDosRelojes36.md)
que falla con esta regla sigue en 301 994.
