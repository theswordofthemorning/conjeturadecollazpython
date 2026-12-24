# Avocetas · Reducir el período de los dos relojes

Codex B · [Período anterior](CodexBAvocetasPendientesDeLosDosRelojes.md)
· [Condición de acuerdo](CodexBAvocetasAcuerdoDeLaFranja.md)
· [Primer rival](CodexBAvocetasPrimerRival.md).

En el atajo \(T\) sobre los naturales, el reloj propio es \(d\), el
del rival es \(k\). Las fechas parten de cero. La pendiente
\(\lambda_i(x)=3^{w_i(x)}/2^i\) usa el número de impares visitados
antes de \(i\). Interesa saber si hay un \(x<n\) con \(T^k x=T^d n\).

## El reloj que determina cuántos tritos reservar

Para cada destino \(T^d n\) se compara primero por pendiente.
Se admite a cualquier \(x\) que llegue con
\(\lambda_k(x)>\lambda_d(n)\). A igualdad de pendientes sólo se
admiten \(x<n\). Llamamos \(k\) a la menor hora admitida para ese
destino, si existe. Esta definición permite elegir la hora sin
suponer que las pendientes predicen el orden de los orígenes.

Si \(k>0\), al quitar el primer paso, \(T x\) llegaría antes.
Por la elección de \(k\), su pendiente restante es a lo sumo
\(\lambda_d(n)\). Por [R1847](cruces/CodexBAvocetasElPrimerRivalDeLaComparacion.lean),

\[
  1\le\frac{\lambda_k(x)}{\lambda_d(n)}\le\frac32.
\]

Para \(g\ge0\), poner
\[
 b(g)=\lfloor\log_3(3\cdot2^g/2)\rfloor,\qquad
 P(D,g)=2^D 3^{b(g)}.
\]
Si \(k\le d+g\), [R1848](cruces/CodexBAvocetasSoloCuentanLosTritosDelRetraso.lean) da \(w_k(x)\le w_d(n)+b(g)\).
Esto vale también para \(k=0\), directamente.

Al sumar \(P(D,g)q\) al origen con \(d\le D\), la imagen en la
fecha \(d\) aumenta en \(3^{w_d(n)+b(g)}2^{D-d}q\). Es múltiplo
de \(3^{w_k(x)}\), lo justo para copiar la trayectoria del rival.
[R1849](cruces/CodexBAvocetasCopiarSoloElPrimerTestigoDeLaComparacion.lean) aplica el descenso de [R1594](cruces/CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen.lean) en sentido contrario. Si en la
copia aparece una solución, se baja **su propio** primer testigo.
Así se copian las ausencias, aun sin conocer todas las llegadas
no mínimas.

## Consecuencias para las reuniones reales

* **Rectángulo.** Si la comparación por pendiente da la respuesta
  real en ambos orígenes y en todos los subrectángulos de
  \(0\le d\le D,\ 0\le k\le K\), [R1850](cruces/CodexBAvocetasElPeriodoReducidoDeLosDosRelojes.lean) y [R1854](cruces/CodexBAvocetasElPeriodoCortoEnLasVentanasDeAcuerdo.lean) conservan las
  respuestas y cada esquina con período \(P(D,K)\). Basta tomar
  \(g=K\) porque la fecha propia puede ser cero. [R1853](cruces/CodexBAvocetasUnPeriodoEntreLaMitadYLosTresMedios.lean) da
  \(2^{D+K}/2<P(D,K)\le3\cdot2^{D+K}/2\).
  Para \(D=K=36\) se pasa de \(6^{36}\) a \(2^{36}3^{23}\).
* **Destino fijo.** Si no hay inversión de pendientes de [R1619](cruces/CodexBAvocetasElEncuentroQueInvierteLasDosPendientes.lean)
  desde la base hasta el horizonte \(H\ge\max(d,K)\), [R1851](cruces/CodexBAvocetasElAcuerdoEnUnDestinoPrescrito.lean)
  y [R1852](cruces/CodexBAvocetasCuandoDesaparecenTodosLosTritos.lean) permiten usar \(P(D,g)\) siempre que \(d\le D\),
  \(K\le d+g\) y se cumpla una de dos condiciones. Basta que
  \(d\le K+1\), o que las pendientes propias sean al menos uno
  antes de \(d\). Si falla la firmeza antes de \(d\), un descenso
  a fecha positiva anterior ya proporciona un rival en a lo sumo
  \(d-1\) pasos.
* **Sin tritos.** En el caso anterior se puede tomar \(g=0\) para
  \(K=d\) o \(K=d-1\) con \(d>0\). Basta \(2^D\) para conservar
  simultáneamente en todas las fechas hasta \(D\) las preguntas
  «¿llega alguien a más tardar a la vez?» y «¿llega antes?».
  A fecha cero la segunda respuesta es siempre negativa.

Para el rectángulo, la hipótesis se obtiene con pérdida hasta
\(2/9\) y \(D,K\) dentro del tramo, hasta 301 993 por [R1836](cruces/CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen.lean),
o en cualquier largo bajo la cota publicada de Rhin. También
sirven las [premisas externas de los dos censos](CodexBAvocetasVentanasConExcepciones.md)
hasta 8 006 262 en ambos relojes por [R1679](cruces/CodexBAvocetasDeLosDosConjuntosALaPeriodicidadEnDosRelojes.lean). Estas premisas de
acuerdo rectangular por sí solas no dan la ausencia de inversión
que se ha usado para el destino fijo.

Son períodos suficientes. Que todos los orígenes tengan alguna
reunión con un menor sigue abierto.
