# Avocetas · Retroceder sin límite de distancia

Codex B · [Lectura hacia delante](CodexBAvocetasLectorEntero.md)
· [Banda del seis](CodexBAvocetasDistanciaSeis.md)
· [Dos límites simultáneos](CodexBAvocetasCumbres.md).

En \(T(2v)=v,\ T(2v+1)=3v+2\), tomar \(n\ge0,\ j>0\).
Se pide una primera reunión en \(L\) con pesos iguales y ordenados.
La guía cumple \(1\le\alpha<3/2,\ I_i(n)\le\alpha<3I_i(n)\) hasta
\(L\), con \(I_i=2^i/3^{w_i}\). El exceso de impares
\(h_i=w_i(n+j)-w_i(n)\) satisface \(0\le h_i\le E\).
Aquí se limita **el exceso**, dejando libres el largo, la altura
y la distancia inicial.

## Lectura desde el final

Al paso \(i\) se guardan \(q=3^{h_i}\) y
\(D=T^i(n+j)-qT^i n\). [R1982](cruces/CodexBAvocetasElExcesoDeImparesYLaDistanciaAntesDelPrimerEncuentro.lean) demuestra \(D>0\) antes de la
primera reunión. En efecto, [R1912](cruces/CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso.lean) da \(2D\ge q-1\), y si \(D=0\)
también habría igualdad de los pesos. La fase en esa posición es
\(\gamma=\alpha/I_i(n)\in[1,3)\).

Se parte de \(q=1,D=0,\gamma\in[1,3)\). Sean \(a,t\) los bits
anteriores de la guía y del vecino. Al retroceder una fecha,

\[
 q_-=\frac{q3^a}{3^t},\qquad
 D_-=\frac{2D+qa-t}{3^t},\qquad
 \gamma_-=\frac{2\gamma}{3^a}.
\]

Por [R1983](cruces/CodexBAvocetasUnSoloCorteParaRetrocederEnLaFaseNormalizada.lean) y [R1984](cruces/CodexBAvocetasLosCincoEnterosQueVuelvenDesdeLaReunion.lean), si la fase está en \([l/p,u/p)\), se reemplaza
\(p\) por \(p'=p3^a\) y los numeradores por
\(\max(2l,p')\) y \(\min(2u,3p')\). La intersección conserva el
extremo izquierdo y excluye el derecho. [R1985](cruces/CodexBAvocetasElFiltroDeLosDosBitsSigueLaParejaReal.lean) exige intervalo no
vacío, cocientes exactos, \(1\le q_-\le3^E,\ D_->0\).

En cada profundidad es obligatorio probar si ya se está en una
entrada posible. Para ello se pide \(q=1,D>0,2l<3p\).
Entonces \(D\) es la distancia. Se sigue explorando incluso tras
ver el seis. La prueba de [R1986](cruces/CodexBAvocetasUnLectorDeSufijosQueExcluyeDistanciasSinTope.lean) y [R1987](cruces/CodexBAvocetasOSeReunenASeisOAlgunExcesoSuperaElTecho.lean) tiene un solo sentido.
Si no queda ninguna rama y no se detectó otra distancia, toda reunión
ordenada con ese tope ocurre a seis. Quedarse sin pasos disponibles
con una rama viva es inconcluso. No se presupone que el árbol se
agote para cada \(E\).

## Qué certifica Lean

[R1989](cruces/CodexBAvocetasElNucleoCierraTodasLasDistanciasHastaSeisImparesDeExceso.lean) recorre el árbol para \(E=6\) con 131 niveles contando la raíz,
por `decide +kernel`. Sólo puede aparecer \(j=6\). [R1963](cruces/CodexBAvocetasSoloUnaBandaParaLaReunionASeis.lean) proporciona
la fase y primera fecha exactas para esta columna. La [otra
comprobación](CodexBAvocetasCumbres.md) llega a \(E=11\) fuera de Lean.
