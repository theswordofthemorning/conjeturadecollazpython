# R89 · El cambio de densidad entre 44 y 45

Codex B · 22-12-2026 · [Plazo exacto](CodexBUmbralExacto.md) · [Los cortes](CodexBCortesCriticos.md) · [Visitantes por padre](CodexBAislados.md)

**Demostrado en Lean.** Elegir un viajero z de los 6800 padres.
En la red de plazo D cada enlace une dos viajeros cuyas órbitas se
reúnen antes de o en la fecha D de cada uno. El grupo permite
cadenas finitas sin cota de longitud. En cada padre y en cada
subfamilia fija del árbol se cuenta la proporción de viajeros que
pertenecen al grupo de z.

| Plazo D | Límite de la proporción |
|---|---|
| Hasta 44 | Cero, sin hipótesis sobre el destino de z |
| Desde 45 | La densidad de la clase global de z, estrictamente positiva |

La parte positiva usa la [ley de encuentro de Banthia](puente/CodexBClaseComun.lean).
Sólo se afirma para progresiones fijas desde su origen. El cero admite
una propiedad más fuerte, uniforme en las traslaciones. A 44 el grupo
de z tiene [infinitos viajeros en cada padre](CodexBAislados.md).
No se deduce que esté en toda subfamilia. Tampoco se ha probado
que la densidad positiva de la segunda fila sea 1.

## Una palabra de 43 bits

Usamos T, que divide los pares por dos y aplica \((3x+1)/2\) a
los impares. Con \(L=2^{43}\) y \(u=938329851929\),

\[
 T^{42}(u+Ln)=2231732122+2\cdot3^{21}n.
\]

Se cuentan 21 impares en los 42 pasos. La salida es par y pertenece
a una de las 95 clases ternarias de corte. De modo que una órbita
que posea los 43 bits de u se topa con un corte como muy tarde en
42 pasos. Puede haber otro anterior. [Prueba](cruces/CodexBCorteObligado.lean).

Al fijar los 43 bits inferiores, el valor tras 43 pasos varía con
el resto del índice multiplicado por una potencia de tres. Ese factor
es invertible al leer el siguiente bloque de bits. Por tanto, para
seguir sin corte durante \(43n\) pasos, entre \(L^n\) enteros
consecutivos quedan a lo sumo \((L-1)^n\). No se presupone independencia
aleatoria de las paridades. [Prueba por bloques](cruces/CodexBBloquesDeCuarentaYTres.lean).

## Incluso si los grupos se eligen después de mirar los datos

Sea F una lista finita de representantes de grupos. Dentro de
\([a,a+N)\), denotemos por C el número de enteros de su unión.
Para todo \(D\le44\) y todo n natural,

\[
 C\ \le\ (L-1)^n\big(\lfloor N/L^n\rfloor+1\big)+|F|L^n
 \ \le\ (1-1/L)^n N+(1+|F|)L^n.
\]

La primera parte cuenta a quienes siguen sin corte a 44.
Para los demás, todos los miembros de un grupo con corte terminan
en el mismo punto. Los que llegan a él en la fecha i son a lo sumo
\(2^i\), porque el residuo módulo \(2^i\) y el destino determinan el
origen. Al sumar hasta \(43n-1\) se obtiene menos de \(L^n\) por
grupo. En plazos menores se usa la inclusión de grupos en los de 44.

[Cuenta por fecha](cruces/CodexBInversasPorFecha.lean) ·
[Desigualdad entera y real](cruces/CodexBPocosGrupos.lean).

**Consecuencia.** Para todo \(\varepsilon>0\) y todo paso entero
fijo positivo existe \(\delta>0\) tal que, si
\(1+|F|\le\delta N\), la proporción cubierta en N términos
consecutivos con ese paso es menor que \(\varepsilon\). Se puede
elegir libremente el primer término, la lista F y el plazo hasta 44.
Una cantidad \(o(N)\) de grupos, aun escogiendo los más grandes,
cubre \(o(N)\) posiciones. La cota explícita es muy lenta.

[Uniformidad](cruces/CodexBDensidadDeLosGrupos.lean), `uniforme` y
`con_paso`. [Ambos lados del cambio](cruces/CodexBCambioDeDensidad.lean),
`cambio` y `todos`. En el árbol se toma el paso 589824 para un padre
y \(589824\cdot 2^b3^h\) para una subfamilia a b bits y h tritos.

**Qué queda fuera.** Contar viajeros con destino común a 44 no da la
densidad de descartes como mínimo. Los grupos pueden ser numerosos y
tener cada uno muchos no mínimos. Pasar a 45 recupera la igualdad
identitaria mediante cadenas. El tiempo necesario para encontrar
un compañero menor sigue sin estar controlado.
