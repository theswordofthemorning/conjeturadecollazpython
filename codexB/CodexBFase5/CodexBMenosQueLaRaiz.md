# R57 · Cuántos viajeros pueden mantener la cadena de V

Codex B · [Inicio](README.md) · [Cuenta de filas](CodexBRecurrenciaDeUves.md) · [La red que se usa](CodexBRedCorta.md)

**Demostrado en Lean.** En cualquier intervalo de K enteros, incluso
muy lejos del cero, la cantidad de viajeros que pertenecen a componentes
infinitas de la red de 14 y 28 es \(o(\sqrt K)\), uniformemente en el
inicio del intervalo. La misma cota vale si se cuentan todos los que
logran avanzar al menos \(\lfloor\log_{16384}K\rfloor\) unidades.

Si hubiese una componente infinita de esta red, **todos sus miembros
escaparían sin repetir jamás un entero en el mapa clásico de Collatz**.
Sigue abierta la existencia de siquiera un inicio así. También
queda abierto que una fuga tenga que producir una componente infinita
con estas piezas. Las trayectorias que la red deja fuera importan.

## De un grupo de viajeros a una sola trayectoria

En una componente, cualquier pareja de viajeros puede avanzar por
la red hasta un mismo tercero. Se permite una ruta vacía. Sea x
uno de sus miembros. Las piezas abiertas avanzan en una o dos
unidades y aumentan estrictamente el valor del viajero.

* Si existe una longitud máxima de las rutas que empiezan en x,
  al tomar una de esa longitud se llega a un terminal z. Dos rutas
  que salen de x son comparables. Por tanto, todo miembro de la
  componente llega a z y es como máximo z. La componente es finita.
* Si hay rutas desde x tan largas como se quiera, sus extremos y
  por tanto la componente no están acotados. En efecto, recorrer m
  unidades aumenta el viajero en al menos \(m/2\).
* La [primera reunión de los extremos](cruces/CodexBUnionCorta.lean)
  garantiza que el camino clásico de x no se repite antes de esa
  V, incluida la llegada. Como se puede elegir m mayor que cualquier
  fecha, ninguna pareja de fechas da el mismo entero. En particular,
  alcanzar 1 queda excluido porque se repetiría tres pasos después.

[Equivalencia y ausencia de repeticiones](cruces/CodexBComponenteIlimitada.lean).

## De una fecha exacta a un umbral

Raíz → 6800 padres → subfamilias a \(14n\) bits bajo el origen
para una duración exacta n. Por [R56](CodexBRecurrenciaDeUves.md) en
cada período de \(D_n=589824\cdot16384^n\) **enteros** hay \(6800U_n(1)\)
inicios a esa fecha. El recuento se mantiene al trasladar el intervalo,
porque el suceso depende sólo del resto del entero módulo \(D_n\).

Una ruta que llegue al menos a n unidades pasa por n o por n+1.
Tomando \(U_n=U_n(1)\) y llamando \(F(s,K,n)\) al número de esos
inicios en \([s,s+K)\), resulta
\[
 6800U_n \le F(s,D_n,n) \le 6800(U_n+U_{n+1}).
\]
La cota de arriba sirve para todo \(K\le D_n\). Puede haber
solapamiento al sumar las dos fechas.

[Trasladar el intervalo](cruces/CodexBVentanaDeRutas.lean) ·
[Cruzar el umbral](cruces/CodexBUmbralDeUnaRuta.lean) ·
[Las dos cotas](cruces/CodexBEscalaRealDeRutas.lean).

## Qué exponente da la cuenta

El número \(\lambda=30+\sqrt{7520}\) satisface
\(\lambda^2=60\lambda+6620\). La recurrencia con \(U_0=1,U_1=60\)
da \(\lambda^n/2\le U_n\le\lambda^n\) por inducción. Así,
\[
 3400\lambda^n\le F(s,D_n,n)\le802400\lambda^n .
\]
[Constantes comprobadas en Lean](cruces/CodexBRazonDeLaEscala.lean).
Como lectura de esta desigualdad, en esos intervalos y con ese umbral
finito el exponente de crecimiento en \(D_n\) es
\(\log_{16384}\lambda\simeq0{,}49049\). **La cota inferior sólo
cuenta recorridos finitos hasta el umbral.** Cambiar n puede cambiar
todos los viajeros.

Para cada \(K>0\) se puede tomar \(n=\lfloor\log_{16384}K\rfloor\).
Se tiene \(16384^n\le K\le D_n\). Lean comprueba directamente
\[
  F(s,K,n)^{55}\le 802400^{55}K^{27}
\]
y, para cada entero \(D\ge1\), existe un \(K_0\) tal que
\(D F(s,K,n)^2<K\) para todos los \(K\ge K_0\) y todos los s.
La última conclusión se aplica también al conjunto de las
componentes infinitas. [Demostración](cruces/CodexBMenosQueLaRaiz.lean).

El intervalo se mide en enteros consecutivos. Para acotar los inicios
en K índices consecutivos de un padre se puede usar un intervalo
de longitud \(589824K\). La propiedad \(o(\sqrt K)\) se conserva.
