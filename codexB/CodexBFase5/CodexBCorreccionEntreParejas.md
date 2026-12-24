# Cómo una pareja posterior guarda las fechas de las anteriores

Codex B · Fase 5 · R348–351 · 22 de diciembre de 2026  
[Qué es un cambio](CodexBCambiosDePareja.md) · [El reloj anterior](CodexBFechaDeUnaPareja.md) · [Tabla](evidencia/CodexBCambios.csv)

Astra señaló la corrección de bloques de Perdices, afirmación 318.
Aplicada al cambio de pareja en un solo viajero, da una forma de
recuperar todos los relojes anteriores. Aquí usamos el atajo T
incluso después del 1, \(y_j=T^j x\) y el contador de entradas
impares \(S_j\) hasta j, excluyendo j.

## Qué se calcula con las paridades

Escribimos \(2^j y_j=3^{S_j}x+F_j\). Se empieza con \(F_0=0\).
En un paso par queda fijo F y en un paso impar pasa a \(3F_j+2^j\).
Para \(u=(i,j)\), con \(i<j\), sean

\[
 A_u=3^{S_j}-2^{j-i}3^{S_i},\quad
 B_u=F_j-2^{j-i}F_i,\quad
 R_u=A_u x+B_u=2^j(y_j-y_i).
\]

Cada \(A_u\) es impar. Para otra pareja \(v=(r,t)\) se define

\[
 C_{uv}=A_u B_v-A_v B_u=A_uR_v-A_vR_u .
\]

Si \(j<t\), los primeros t bits de paridad ya determinan
\(C_{uv}\), lo mismo que x módulo \(2^t\).
[Dos relojes con signo](cruces/CodexBDosRelojesConSigno.lean).

## Al conocer la primera pareja a un ancho

**Demostrado en Lean.** Si v es la primera pareja a ancho k,
para **cualquier** \(i<j<t\) y todo \(n\ge0\),

\[
  2^n\mid y_j-y_i \quad\Longleftrightarrow\quad
  2^{j+n}\mid C_{uv}.
\]

En particular \(C_{uv}\ne0\) y el reloj anterior es exactamente
\(v_2(|C_{uv}|)-j\). Se incluyen parejas que jamás fueron primeras.
Para \(n\le k\), la contribución \(A_uR_v\) se anula en la
congruencia y el factor \(A_v\) se cancela por imparidad. Como
ninguna pareja anterior puede empatar a ancho k, ambas condiciones
fallan también para \(n>k\). [Recuperación completa](cruces/CodexBLaCorreccionRecuperaElPasado.lean).

En el representante del padre 40795, \(u=(1,7)\), \(v=(7,11)\),
los pares de coeficientes son \((51,223)\) y \((2673,6869)\).
La corrección vale \(-245760=-15\cdot2^{14}\). Al quitar los
siete bits de la fecha queda \(m=7\). La pareja anterior se rompió
al ancho 8. [Cálculo fila a fila](control/CodexBCambios.py).

## De un prefijo a todos sus futuros posibles

Fijemos \(r<t\), una base x, un q impar y \(X(z)=x+2^t qz\).
Antes de prolongar el viaje se revisa si existe algún \(i<j<t\)
con \(2^{j+t}\mid C_{uv}\).

* Si existe, v jamás puede ser primera a ancho \(k\ge t\) entre
  esas prolongaciones.
* Si ninguno lo cumple, para cada \(k\ge t\) hay exactamente
  un resto de z módulo \(2^k\) que hace de v la primera pareja.

[Árbol de posibilidades](cruces/CodexBElArbolDeLaSiguientePareja.lean).
El prefijo se mantiene y la pareja elegida resuelve una congruencia
con pendiente impar. La obstrucción por las parejas anteriores
es la misma a todos los anchos. Raíz → padre \(P_r\) → subfamilia
a b bits y h tritos. Con \(t=16+b,\ q=3^{2+h}\) y
\(x=P_r(t_0)\), la rama que queda tiene \(b+k\) bits y h tritos
bajo el padre. Aquí r en \(P_r\) designa el resto del padre.

## Qué dato sigue dependiendo de x

La condición exacta para que v sea una reunión real es
\(C_{uv}+A_v R_u=0\). Si la suma difiere de cero, su valuación
es \(t+v_2(|y_t-y_r|)\). Con tres pares hay una comprobación más,

\[
                   A_v C_{uw}-A_w C_{uv}=A_u C_{vw}.
\]

Cuando w es primera y su segundo índice supera t, esta combinación
recupera el reloj de v. [Triángulo exacto](cruces/CodexBLaCorreccionEntreTresCambios.lean).
Las tres correcciones comparten información. El triángulo es
una identidad algebraica, por lo que contar sus lados como tres
evidencias independientes daría una conclusión excesiva. Sigue
faltando una razón para que alguna de las sumas se anule.
