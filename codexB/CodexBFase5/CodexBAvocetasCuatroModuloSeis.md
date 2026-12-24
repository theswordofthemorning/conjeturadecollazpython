# Avocetas · Las distancias cuatro módulo seis

Codex B · [El atajo](CodexBAvocetasRamaInversa.md)
· [La guía](CodexBAvocetasUnSoloAdelanto.md)
· [Examen finito por distancia](CodexBAvocetasUnaDistancia.md).

Para el mapa \(T\) sobre naturales, \(w_i(n)\) cuenta los impares
visitados en fechas \(0,\ldots,i-1\) e \(I_i(n)=2^i/3^{w_i(n)}\).
La pregunta sobre un atajo a cualquier altura se puede escribir así.

1. Elegir una distancia \(j\equiv4\bmod 6\), una fase racional
   \(1\le\alpha<3/2\), un origen \(n\) y un largo \(L\).
2. Para \(0\le i\le L\) exigir \(I_i(n)\le\alpha<3I_i(n)\)
   y \(w_i(n)\le w_i(n+j)\).
3. Pedir \(T^L n=T^L(n+j)\) y \(w_L(n)=w_L(n+j)\).

[R1910](cruces/CodexBAvocetasUnaSolaDistanciaAdmisibleDecideTodosLosHorizontesGrandes.lean) demuestra que **existe una elección así si y sólo si existe
un atajo**. También vale si en el paso 1 se pide \(j\equiv1\bmod 3\)
y en el 2 se quita la comparación entre los dos pesos. En ese caso
la vuelta usa `repite` y la ida conserva los requisitos más fuertes.
El resultado se refiere a la rama inversa. No se ha identificado
su existencia con la conjetura de Collatz.

## Cómo aparece la distancia

Sea \(k=L+1\) la primera hora de una llegada ganadora a un extremo
inverso \(y\) de largo al menos \(L+2\). Es activa por [R1897](cruces/CodexBAvocetasElPesoEnTodosLosCortesDelPrimerRival.lean).
Escribir \(f_i=\lfloor i\log_3 2\rfloor\).
En el perfil de largo \(L+2\), los primeros pasos son impar y par
porque \(f_{L+2}=f_L+1,\ f_{L+1}=f_L\). Si \(n\) es la visita tras
esos pasos, \(n\equiv1\bmod3\) y \(w_i(n)=f_L-f_{L-i}\), por [R1904](cruces/CodexBAvocetasDosPasosFijanElRestoDeLaGuia.lean).
[R1903](cruces/CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil.lean) da la fase \(\alpha=2^L/3^{f_L}\), pues
\(\alpha/I_i(n)=2^{L-i}/3^{f_{L-i}}\in[1,3)\).

El rival \(x\) empieza por un impar. Queda \(z=T x\equiv2\bmod3\).
[R1905](cruces/CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales.lean) da \(w_L(z)=w_L(n)\), llegada común y \(w_i(z)\ge w_i(n)\)
porque cada sufijo anterior habría ganado por sí solo si hubiera
tenido un impar más. Por [R1906](cruces/CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis.lean) se tiene

\[
  4(z-n)=\sum_{i=0}^{L-1}(I_i(n)-I_i(z)).
\]

En particular \(z\ge n\). Como \(z\ne n\) hay al menos un paso y
\(n,z\) son impares al principio de este tramo. Por tanto \(j=z-n\)
es par y vale uno módulo tres. Además \(8j\le3L\). Por [R1907](cruces/CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino.lean) para
probar `Dura H` basta descartar **para todo largo** las distancias
admisibles con \(8j\le3(H-1)\).

## Por qué también basta encontrar una

Cada peso de \(n\) queda fijado por \(\alpha\). La fase se puede
aumentar un poco sin cambiar ninguno de los primeros \(L\) pesos.
[R1908](cruces/CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio.lean) usa la recurrencia de intervalos de [R1708](cruces/CodexBAvocetasUnPlazoFijoParaCualquierPosicionInicial.lean) para encontrar, con
huecos acotados, \(M\ge L\) con \(2^M/3^{f_M}\) en esa franja y
\(M+1\) activa. El extremo izquierdo incluido y el derecho excluido
importan para la definición del perfil.

Dos orígenes con esos pesos tienen el mismo resto módulo \(2^L\).
Por [R1909](cruces/CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto.lean) la reunión a distancia \(j\) se conserva en todas las
copias, porque a igual peso final las dos imágenes se trasladan
por igual. Se continúa la reunión hasta \(M\). La copia obtenida
de un extremo inverso vuelve a tener resto uno módulo tres. El
rival a distancia \(j\) admite así un paso impar por detrás.
Su peso total resulta \(f_M+1\), suficiente para ganar en \(M+1\).
