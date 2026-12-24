# Avocetas · El camino inverso es también suficiente

Codex B · [El lector](CodexBAvocetasExcesoSinDistancia.md)
· [Los plazos](CodexBAvocetasPlazosUniformes.md)
· [Partir de la última bajada](CodexBAvocetasDesdeElCruce.md).

En el mapa abreviado \(T\) sobre los naturales, un estado
\(v=(p,l,u,q,D)\) recoge el intervalo \([l/p,u/p)\), el factor
ternario y el desplazamiento. Se empieza con \((1,1,3,1,0)\).
Para retroceder un paso se prueban \(a,t\in\{0,1\}\). El nuevo
estado se obtiene por

\[
 p'=p3^a,\quad l'=\max(2l,p'),\quad u'=\min(2u,3p'),\quad
 q'=q3^a/3^t,\quad D'=(2D+qa-t)/3^t .
\]

Se exigen \(l'<u'\), divisiones exactas y \(q',D'>0\).
Una **apertura** es un estado con \(q=1,\ D\equiv4\bmod 6\) y
\(2l<3p\). Las tres condiciones son simultáneas. `Vuelve` en
[R2042](cruces/CodexBAvocetasLaLecturaInversaTambienCertificaEnSentidoDirecto.lean) registra la relación entre dos estados y el número de pasos.

**[R2045](cruces/CodexBAvocetasUnCaminoDesdeLaRaizEquivaleALosPlazos.lean).** Para todo \(H\), `Plazos H` equivale a alcanzar una
apertura en \(L<H\) pasos desde el estado inicial. Para decidir si
existe algún plazo se quita la cota \(L<H\). La regla ya no necesita
elegir distancia, origen ni fase. Se sigue buscando una duración.

## Por qué no se admiten trayectorias ficticias

1. Una vez alcanzada la apertura, tomar \(\alpha=l/p\). Por [R2038](cruces/CodexBAvocetasLosExtremosDelIntervaloQueSeLeeAlReves.lean)
   el intervalo no está vacío y \(1\le\alpha<3/2\). [R2037](cruces/CodexBAvocetasTodaFaseDeLaFranjaTieneUnOrigenParaCualquierLargo.lean) construye
   un \(n<2^L\) con esa fase. Se toma \(x=n+D\).
2. En la lectura directa, en cada posición \(i\) se mantiene
   \(\gamma=\alpha/I_i(n)\) dentro del intervalo del estado,
   \(q3^{w_i(n)}=3^{w_i(x)}\) y \(T^i x=qT^i n+D\), usando el
   \(D\) de esa posición. Los símbolos \(w_i\) cuentan impares
   antes de \(i\) y \(I_i=2^i/3^{w_i}\).
3. [R2039](cruces/CodexBAvocetasElCaminoInversoFijaTambienElPasoDirectoDeLaGuia.lean) lleva la fase de un hijo al intervalo de su padre por
   \(\gamma\mapsto3^a\gamma/2\). Eso obliga al bit \(a\) de la
   guía. Para el vecino, la ecuación \(3^t y+t=2(qTz+D)\) para
   las visitas \(z,y\) en el hijo obliga a \(y\bmod2=t\).
   [R2040](cruces/CodexBAvocetasLaDivisionExactaDelLectorDeterminaElBitDelVecino.lean) y [R2041](cruces/CodexBAvocetasUnaRamaAceptadaRespetaLosPesosYLasVisitas.lean) recuperan los dos pasos y el orden de los pesos.
4. Por [R2042](cruces/CodexBAvocetasLaLecturaInversaTambienCertificaEnSentidoDirecto.lean) y [R2043](cruces/CodexBAvocetasUnaDistanciaAdmisibleAlFinalDelRetrocesoProduceUnaPrimeraReunion.lean) las visitas son distintas antes de la raíz,
   donde se igualan con el mismo peso. Recíprocamente [R2044](cruces/CodexBAvocetasCadaTramoAlineadoDaUnCaminoDelLector.lean)
   reconstruye el camino desde toda primera reunión ordenada
   admisible. Para cualquier otra basta recortar a la primera.

El resultado se refiere al criterio de la guía para plazos uniformes.
La pregunta del amarre de cuatro ramas de R653 sigue abierta.
