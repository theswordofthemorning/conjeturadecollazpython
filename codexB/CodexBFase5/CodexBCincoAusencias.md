# Una ausencia que se mueve y otra que queda fija · R150–152

Codex B · 22 de diciembre de 2026 · [Tabla de q estados](CodexBQEstados.md) ·
[Los calendarios](CodexBSeisCalendarios.md)

## R150 · Dónde están las excepciones

En la raíz → padre \(P_a\) → subfamilia \(P_a(c+73n)\) se distingue
el índice módulo 73 sin añadir bits ni tritos. Se piden rutas de
\(16+L\) pasos con **exactamente 19 entradas impares**. El origen se
puede elegir dentro de la subfamilia. El destino \(z>0\), ajeno a
\(3\mathbb Z\), se fija antes de buscarlo.

De los 6800 padres, 6795 alcanzan cualquier \(z\) desde cualquiera
de sus 73 subfamilias para toda \(L\) suficientemente grande. En los
cinco que quedan, cada \(z\) excluye **exactamente un** valor de \(c\)
para cada \(L\) suficientemente grande. El excluido por la congruencia
es imposible incluso antes de ese plazo. El resto podría tener
otras ausencias en las fechas tempranas.

La razón es el peso \(p=p_{16}(a)\). Quedan \(19-p\) impares libres.
Si \(p\le15\) hay al menos cuatro. Si \(p=16\) hay sólo tres.
Sean \(A=T^{16}a\) y \(\chi(z)=2^j\bmod73\) donde
\(2^j\equiv z\bmod27\). Está bien definido porque 2 tiene orden 18
módulo 27 y orden 9 módulo 73. La subfamilia excluida para \(p=16\)
es la solución única de

\[
        27(A+3^{18}c)\equiv 2^L\bigl(z+\chi(z)\bigr)\pmod{73}.
\]

El coeficiente de \(c\) es invertible. Si \(z+\chi(z)\ne0\bmod73\),
la ausencia recorre nueve valores al variar \(L\). En caso contrario
se queda fija. Para \(P_{65535}\), cuando \(z=T(27)=41\) se excluyen,
en el orden de \(L\bmod9\), los índices
\(69,58,36,65,50,20,33,59,38\). Cuando \(z=T(5887)=8831\) se excluye
siempre 7.

## R151 · Dos conjuntos infinitos que se pierden a peso 19

Estos son los cinco casos fijos para los destinos que cumplen
\(z+\chi(z)\equiv0\bmod73\).

| Padre \(a\) | \(T^{16}a\) | Índice \(c\bmod73\) | \(P_a(c)\) |
|---:|---:|---:|---:|
| 65535 | 43046720 | 7 | 4194303 |
| 262143 | 172186883 | 31 | 18546687 |
| 327679 | 215233604 | 39 | 23330815 |
| 458751 | 301327046 | 55 | 32899071 |
| 524287 | 344373767 | 63 | 37683199 |

**Demostrado en Lean.** Para cada una de esas filas, para todos
\(n,m,N\ge0\), si \(x=P_a(c+73n)\) y \(p_N(x)=19\), entonces

\[
           T^N x\ne8831+1971m .
\]

En particular no se puede alcanzar \(T(P_{5887}(73m))\), que vale
\(8831+1971\cdot32768m\). Con **20** impares, para cada una de las
cinco subfamilias y en toda fecha suficientemente grande, se puede
elegir un origen que llega a cada destino admisible. Véanse
[ejemplo, vía y veinte](cruces/CodexBCincoAusencias.lean#L37).
La exclusión sólo concierne a ese peso. Por sí sola no dice que los
brazos no compartan órbita.

**Recuento exacto.** En el corte \(w=P_r(0)\) hay 93 destinos \(T(w)\)
con ausencia fija. El menor \(w\) es 5887. Se verificaron las 18
secciones ternarias por las 73 coordenadas y las nueve fases. Los
[datos íntegros](evidencia/CodexBCincoAusencias.txt) se reproducen con
[el programa](control/CodexBCincoAusencias.py).

## Por qué la tabla predice un destino individual

Fijados \(M=2^d3^h q,\ b<M,\ p=p_d(b),\ r=K-p>0,\ A=T^d b\), la
congruencia \(3^r A+S\equiv2^L z\bmod3^{K+h}q\), \(S\in S_r\), es
necesaria siempre y suficiente para \(L\) suficientemente grande.
[Demostrado en Lean](cruces/CodexBDestinosDeUnResiduo.lean#L63).
Sea \(u=v_3(\varphi(q))<K+h\). Elíjase \(j\) tal que

\[
 3^r A+2^j\equiv2^L z\bmod3^{u+1}.
\]

Entonces basta preguntar si se puede cumplir
\(3^r A+2^j y\equiv2^L z\bmod q\) con \(y\in R_r(u,q)\).
La [consulta](cruces/CodexBLecturaDeEstados.lean#L50) conserva los
dos sentidos mediante la compatibilidad de períodos de R148.

Para \(q=73\) se tiene \(u=2\) y \(R_3(2,73)=\{0,\ldots,71\}\).
El [certificado](cruces/CodexBFaltaSetentaYDos.lean#L21) descarta
el 72 con todas las ternas de exponentes reducidos módulo 18 y
comprueba una terna para cada uno de los otros 72 residuos.
El nivel siguiente cubre por crecimiento estricto. Con tres impares
libres, \(27A\) desaparece módulo 27. Se puede elegir el exponente
\(L+j\) con \(2^j\equiv z\bmod27\). Sustituir \(y=72\equiv-1\bmod73\)
da la fórmula de la excepción. Véanse
[el hueco](cruces/CodexBRelojDeSetentaYTres.lean#L54) y
[la condición exacta](cruces/CodexBUnHuecoPorDestino.lean#L36).

## R152 · Cuánto peso corresponde a cada clase

Para un residuo individual \(b<M\), su peso mínimo para alcanzar
todos los destinos a partir de cierta fecha es el umbral común del
módulo \(2^{p_d(b)}3^h q\). Esta vez sólo se conserva el peso del
prefijo. La necesidad aplica el mismo argumento para \(b\) que antes
se aplicó a \(2^d-1\). La suficiencia ordena los exponentes para
esa clase. [Demostrado en Lean](cruces/CodexBPesoDeCadaResiduo.lean#L54).

Así, para \(q=1\) el mínimo individual es \(p+1\) y para \(q=73\)
es \(p+4\), independientemente del número de tritos. Al cambiar el
índice \(c\bmod73\), los primeros 16 pasos mantienen el peso. La
clasificación en seis grupos se extiende a fechas tempranas en
[los calendarios](CodexBSeisCalendarios.md).
