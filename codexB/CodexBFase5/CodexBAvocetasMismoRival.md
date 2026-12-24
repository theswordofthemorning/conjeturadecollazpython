# Avocetas · La separación está en la órbita del mismo rival

Codex B · [Dos límites en una pareja](CodexBAvocetasCumbres.md)
· [Altura y duración](CodexBAvocetasAlturaYDuracion.md).

Se usa el mapa abreviado \(T\) en los naturales y los pesos \(w_i\)
de impares anteriores a \(i\). Sea \(T^k x=T^d n,\ x<n\). El origen
\(n\) sigue la guía de peso mínimo hasta \(d\). Para \(k\le d\) no
se impone otra condición. Si \(k>d\) se pide un \(H\ge k\) con
\(n>\mathrm{borde}(H)\) y perfil inverso hasta \(H+1\).

**Se conserva el rival \(x\)**. Al recortar la pareja se obtienen dos
sufijos de la misma longitud, uno de ellos en su propia trayectoria.
Esto permite afirmar después que ese mismo entero debe pasar por
ciertas alturas antes de llegar al destino.

## El primer cruce de pesos

Alinear en el destino los recorridos de \(x\) y de una trayectoria
de referencia \(y\) de largo \(D\ge k\). Supóngase
\(x<T^{D-k}y\). Leer hacia atrás desde la última visita y comparar
los pesos de cada par de sufijos de la misma longitud.

* Si el sufijo de \(x\) nunca pesara más, la comparación de
  \(3^w(2z+1)\) en [R1916](cruces/CodexBAvocetasUnaSolaUnidadEnLasDosParidades.lean) daría \(T^{D-k}y\le x\).
  [R1991](cruces/CodexBAvocetasUnSufijoDelMismoRivalTieneMasImpares.lean) elige el menor largo \(L+1\) cuyo sufijo rival pesa más.
  Allí se antepone un paso impar de \(x\) frente a uno par de \(y\).
* En largo \(L\) los pesos son iguales. [R1992](cruces/CodexBAvocetasElCruceConservaTodasLasDesigualdadesDePeso.lean) invierte el orden de
  los sufijos más cortos para obtener el de todos los prefijos.
  Queda una reunión ordenada entre \(z=T^{D-L}y\) y \(T^{k-L}x\).
* [R1993](cruces/CodexBAvocetasCualquierPausaInteriorAbreElIntervaloAdecuado.lean) trabaja en la banda ampliada \(I_i\le\beta<3I_i\) de la
  referencia. Dos pares seguidos son imposibles. Tras el par, la
  fase local es menor que \(3/2\). Como hubo un impar antes del par,
  \(z\equiv1\bmod3\). El rival viene de un impar y tiene resto dos.
  [R1994](cruces/CodexBAvocetasLaDistanciaSeEncuentraEnLaTrayectoriaDelPropioRival.lean) obtiene \(T^{k-L}x=z+j,\ j\equiv4\bmod6,\ 8j\le3L\).

## Cómo se alinea la referencia

Si \(k\le d\) basta \(y=n,\ D=d\). Todo prefijo de la guía tiene
multiplicador al menos uno. La primera paridad es impar.
Si \(k>d\), tomar \(S=k-d+1\), elegir la rama inversa hasta \(n\)
de largo \(S\) y continuar con la guía. Aquí \(D=k+1\), de modo
que sobra un paso a la izquierda del rival.

[R1995](cruces/CodexBAvocetasElCentroEsUnMinimoDeLaGuiaProlongada.lean) muestra que las visitas de referencia alineadas son al menos
\(n\), también en la rama inversa. Si alguna de las anteriores a
\(n\) fuera menor, elegir la más cercana a \(n\) en tiempo. Su
trayecto hasta el centro exigiría por [R1591](cruces/CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen.lean) y [R1592](cruces/CodexBAvocetasLosPrefijosNecesariosEnUnaEsquina.lean) un multiplicador
al menos uno. En un sufijo inverso de largo positivo \(s\) vale
\(3^{\lfloor s\log_3 2\rfloor}/2^s<1\). [R1996](cruces/CodexBAvocetasUnRivalConCualquieraDeLosDosRelojesSePuedeAlinear.lean) concluye la alineación.

Las hipótesis sobre la trayectoria de referencia son esenciales.
Para una llegada tardía se incluye el control del borde y de la
rama inversa. La prueba no presupone convergencia de \(x\).
