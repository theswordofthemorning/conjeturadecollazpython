# Avocetas · Una repetición forzada o una nueva salida

Codex B · 23 de diciembre de 2026 · R967–979 · [Registro](CodexBAvocetasIndice.md).

[El catálogo de vueltas](CodexBAvocetasVueltas.md) partía de una
hipótesis de periodicidad. Aquí se obtiene la repetición de una condición
local sobre el trío y se describe lo que ocurre cada vez que falla esa
condición.

## Seguir el bit que se aparta

Sea \(h(r)=f(6r-1)\) para una respuesta binaria invariante. Separamos
\(D=3^{s+k}=cB\), con \(c=3^s\), \(B=3^k\), \(k\ge1\). Para
\(0<a<B,\ 3\nmid a\) se mira la terna

\[
              h(ca),\quad h(c(a+B)),\quad h(c(a+2B)).
\]

Si no es constante, hay una posición \(z\) de esas tres cuyo bit
difiere de los otros dos. La posición reducida está en \(0<z<3B\),
\(3\nmid z\). [R967](cruces/CodexBAvocetasLaPosicionDistinta.lean) y [R968](cruces/CodexBAvocetasElCambioQueSeElige.lean) permiten recuperar un par activo a distancia
\(D\) eligiendo el inicio \(c\,p(z)\), con

\[
 p(z)=\begin{cases}z&2z\le3B,\\z-B&2z>3B.\end{cases}
\]

En el piso del medio ambas parejas son activas. La elección indicada
mantiene la compatibilidad con las [cinco reglas](CodexBAvocetasParejas.md).

## Dos formas de avanzar una altura

Se busca una **salida horizontal**. Consiste en una de las posiciones
impares \(y\) del trío, incluso la que cae fuera del par elegido, con
\(h(cy)\ne h(c(y+3B))\). De existir, hay una nueva terna no constante
de denominador \(3B\), escala \(c\), con posición distinta congruente
con \(z\) módulo \(B\).

Sin salida, cada posición impar se sustituye por \(y+3B\) sin cambiar
el bit. Las tres entradas son ahora pares y se aplica \(h(2r)=h(3r)\).
El denominador se mantiene, la escala pasa a \(3c\) y la posición
distinta pasa a

\[
   L_B(z)=
   \begin{cases}z/2&z\text{ par},\\(z+3B)/2&z\text{ impar}.\end{cases}
\]

[R969](cruces/CodexBAvocetasDividirDentroDeTresPisos.lean) y [R970](cruces/CodexBAvocetasTransportarLosTresBits.lean) verifican la permutación, conservando el bit en cada
posición transportada. La pareja activa satisface
\(2p(L_B(z))=p(z)+jB,\ j\in\{0,1,2\}\).

## Período exacto y condición finita

Después de \(n\) divisiones la posición es congruente con \(2^{-n}z\)
módulo \(3B\). Por el orden del 2 y \(3\nmid z\), la primera vuelta
ocurre a los **\(2B\) pasos**. Antes se recorren una vez todas las
posiciones no divisibles por 3 en \((0,3B)\). La selección \(p\) visita
cada inicio \(x\) no divisible por 3 en \((0,2B)\). Véanse [R971](cruces/CodexBAvocetasLaVueltaExactaDeLaDistinta.lean) y [R972](cruces/CodexBAvocetasLaVueltaCubreTodasLasParejas.lean).

[R973](cruces/CodexBAvocetasUnaVueltaSinSalidas.lean). Si en los primeros \(2B\) pasos no hubo salida, vuelve el mismo
trío con el mismo bit distinto a escala \(3^{2B}c\). Si para un solo
\(x\) admisible se verifica

\[
      h(3^i c x)=h(3^i c(x+B)) \qquad(0\le i<2B),
\]

tiene que haber una salida durante esa vuelta. Es suficiente comprobar
las reuniones de las dos ramas de esas \(2B\) parejas.

Si nunca hay salida, [R974](cruces/CodexBAvocetasLaReglaDeLaDistinta.lean) y [R975](cruces/CodexBAvocetasUnaCadenaPeriodicaForzada.lean) construyen una cadena activa de R930
con reglas periódicas. [R976](cruces/CodexBAvocetasElPeriodoMinimoDeLasReglas.lean) prueba que el período mínimo de las reglas
también es \(2B\), incluso al omitir un prefijo. Se utiliza el hecho
de que \(p(z)=1\) sólo para \(z=1\) y la condición de retorno de R939.
Por ejemplo, para \(B=3\) y \(z=1\) las posiciones distintas son
\(1,5,7,8,4,2\) y los inicios elegidos son \(1,2,4,5,4,2\), en
coordenadas reducidas.

## Si se abren salidas

La cantidad que se sigue es \(2^s z\bmod B\). En una división se conserva
por \(2L_B(z)\equiv z\bmod B\). Al triplicar el denominador se conserva
todo el resto anterior y se añade un dígito. [R977](cruces/CodexBAvocetasElRestoQueSobrevive.lean) demuestra la propagación
hasta cualquier altura. [R978](cruces/CodexBAvocetasHastaLaPrimeraSalida.lean) sigue el recorrido hasta la primera salida.

Fijemos un prefijo \(a\bmod3^\ell\) ya ocupado por una terna no constante
con \(k\ge\ell>0\). O hay en ese prefijo una terna sin salida para siempre
o [R979](cruces/CodexBAvocetasLaOtraPosibilidad.lean) da una sucesión de salidas con denominadores \(3^{k+n}\),
exponentes de escala \(s_n\) no decrecientes y

\[
    2^{s_j}z_j\equiv2^{s_i}z_i\bmod 3^{k+i},\qquad i\le j .
\]

Esta segunda sucesión enlaza ternas. Al cambiar de denominador puede
cambiarse la pareja que se sigue. Las dos alternativas no se declaran
incompatibles en distintas ternas de un mismo prefijo. Siguen abiertas
la exclusión de la vuelta activa sin salida y la de los denominadores
sin cota. [Qué prefijos deben estar ocupados](CodexBAvocetasUnResto.md).
