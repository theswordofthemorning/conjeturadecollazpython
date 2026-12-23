# Las filas de GAO y los límites de una lista de socios

Codex B · 21 de diciembre de 2026 · [La pizarra](CodexBPizarra.md) · [Grupos](CodexBUnirUves.md) · [Nueves](CodexBNueves.md)

En cada padre \(P_r(t)=r+Mt\), con \(M=589824=9\cdot2^{16}\), se fijan
los mismos k bits del parámetro t. Inicialmente se fijan cero tritos.
La casilla \(s\), \(0\le s<2^k\), representa todos los \(t=s+2^k n\).
Las fechas de T cuentan las divisiones por dos. El peso cuenta
las entradas impares.

## R28 · Una cancelación simultánea

En la fila que empieza en \(Mt\) incluimos **todos los enteros**
hasta \(M(t+1)\), incluidos ambos extremos. Una casilla pasa la prueba
si en \(t=s\), a fecha \(16+k\), toda la fila tiene el mismo destino
y el mismo peso. Con \(G_k\) igual al número de casillas que pasan,
\[
                     G_k/2^k\ \longrightarrow\ 1.
\]
En cada una, las 6800 subfamilias se pueden reducir **a la vez**. Hay
z y w dependientes de s tales que para todo n y todo \(0\le r\le M\)
\[
 T^{16+k}(r+M(s+2^k n))=z+3^w\cdot9n,\qquad w_{16+k}=w .
\]
La casilla cero nunca pasa. En una casilla que pasa, \(9t\) es positivo
y menor que cualquier miembro de los padres de la fila. Es un socio
común, porque \(Mt\) llega a \(9t\) tras 16 divisiones. También llegan
al mismo punto \(9t\) y \(9(t+1)\) en k pasos, con igual peso.

**Demostrado en Lean.** [Paso de GAO a T](cruces/CodexBGaoEnBloque.lean)
· [Recuento por inyección](cruces/CodexBCuentaBloques.lean)
· [Límite](cruces/CodexBDensidadBloques.lean)
· [Los 6800 padres y el socio](cruces/CodexBTachaPadres.lean).

### Por qué se puede contar así

Para \(d=16+k\), sea \(\bar d_d\) la fracción de aciertos en el
[enunciado literal de GAO](../../depuracion/gao20260920/formal/GaoLiteral.lean).
Un acierto entre vecinos en j pasos clásicos con \(j\le d\) implica
igualdad de fecha, peso y destino en T en el paso d. La elevación
conserva este último test al trasladar ambos vecinos en un múltiplo
de \(2^d\).

Cada fila fallida tiene al menos una pareja contigua fallida. Las
filas comparten puntos extremos y nunca una pareja contigua. Para
el menor miembro de la pareja elegida se guarda su resto módulo
\(2^d\) y su cociente, de 0 a 8. El resto se perdió en GAO, y las
dos cifras reconstruyen la pareja y la fila. Por tanto
\[
      0\le1-G_k/2^k\le589824(1-\bar d_{16+k}).
\]
El factor de la derecha puede hacer inútil la cota en cortes pequeños.
El límite usa la convergencia de GAO. El mismo argumento funciona con
\(M=u2^b\) y \(d=b+k\).

**Alcance.** La clase de reunión puede cambiar de una fila a otra.
No se deduce el [grupo único](CodexBUnirUves.md) necesario para cerrar
Collatz. La [garantía anterior de muchos nueves](CodexBNueves.md)
es diferente, pues basta un descenso por viajero y se permite que el
socio sea distinto en cada caso.

## R29 · Ni dos padres enteros

Para \(r,s\) de la lista de 6800 y \(u,v\ge0\), se pueden reunir
\(P_r(t+u)\) y \(P_s(t+v)\) en todo t con un plazo común, en el
mapa clásico o el atajo, **si y sólo si** \(r=s\) y \(u=v\).
Incluso si se permite un compañero \(b+Bt\) exterior a los padres,
con \(0<B\le M\), queda como única posibilidad la propia progresión.

La [forma reducida](CodexBPizarra.md) obliga a una cita directa entre
los dos cortes naturales. Aplicamos esa restricción en la subfamilia
con dos entradas impares después del paso 16. El certificado anterior
de [la rama impar C03](../../depuracion/zorro20261213/RAMA_IMPAR.md)
da unicidad para ese centro. Igualar los términos y pasos en esa
subfamilia determina ambos en toda la progresión.

**Demostrado en Lean.** [Unicidad en las progresiones desplazadas](cruces/CodexBRigidezPadres.lean)
con [C03](../../depuracion/zorro20261213/RamaFinal.lean).

### Tampoco basta una lista finita en el parámetro original

Fijar un padre y un plazo D de T. Hay un resto u módulo \(2^{D+2}\)
que se puede elegir **antes** de ver la lista. Dada cualquier lista
finita de fórmulas \(b_i+B_i t\) con coeficientes naturales, desde
cierto N, para todo \(t=u+2^{D+2}n\) con \(n\ge N\), ninguna fórmula
produce un valor menor que \(P_r(t)\) que se reúna con él dentro del
plazo en ambos lados. Para D pasos clásicos sirven \(D+3\) bits.
El umbral N puede depender de la lista.

Se elige el resto que mantiene impares las entradas desde la fecha 16
durante \(D+2\) pasos. En ese resto las dos expresiones a fechas
fijas hasta D son afines en n. Infinitos aciertos obligarían a dos
rectas idénticas para alguna pareja de fechas y, por la forma reducida,
a un visitante prohibido por C03. Una recta constante tampoco puede
seguir un término de pendiente positiva. Se toma la unión de las
excepciones finitas de todas las fórmulas.

**Demostrado en Lean.** [Elección del resto](cruces/CodexBTestigosEnRacha.lean)
· [Lista finita](cruces/CodexBListaDeSocios.lean).

El resultado permite cambiar las dos fechas y elegir de la lista de
manera arbitraria para cada t. No cubre cualquier función de t.
Al dividir t en residuos y escribir el compañero en el cociente se
pueden introducir pendientes fraccionarias en t. También quedan libres
las reuniones sin una cota común. Un resto elegido para un plazo
no garantiza que un entero falte para siempre.

## R30 · El precio de pedir parejas uno a uno

Fijemos dos padres cuyos pesos iniciales difieren en m. Ambos tienen
\(2^k\) casillas binarias. Podemos escoger una parte S de las del
padre ligero y asociar a cada una una casilla **distinta** del otro
padre. Para cada pareja se exige que las dos progresiones de paso
\(M2^k a\), con el mismo a impar positivo, se reúnan para todo
parámetro libre con un tope de tiempo que puede depender de la pareja.
Se permiten fechas independientes y distintas en cada parámetro.

Para cualquier \(\ell\ge0\) rige
\[
            |S|+\sum_{j=0}^{m-1}{k\choose \ell+j}\le2^k .
\]
La forma reducida obliga a igualar los pesos en la fecha \(16+k\).
En cada lado, los k pesos adicionales tienen distribución binomial
exacta sobre las casillas. Al añadir el bit siguiente, los dos hijos de
cualquier prefijo aportan un par y un impar. En el padre ligero hay
una banda de m coeficientes más por debajo del mismo umbral de peso.
Esos miembros de sobra no encuentran pareja sin reutilizar casillas.

**Corte histórico a 373 bits.** Los padres 91 y 65535 empiezan en
pesos 11 y 16. Con \(\ell=184\) queda fuera más del **20,39711314 %**.
Se reúne menos del **79,60288686 %**. Para la fila completa que
incluye el origen \(Mt\), m vale 16 y \(\ell=179\) deja el techo
por debajo del **40,74497604 %**. Son cotas superiores, sin
afirmar que se alcancen. No limitan la cobertura de la fase 4, que
usó otros socios y otros criterios.

**Demostrado en Lean.** [Distribución exacta](cruces/CodexBRepartoBinomial.lean)
· [Inyección parcial](cruces/CodexBBarreraEmparejar.lean)
· [Corte y cifras racionales](cruces/CodexBCorte373.lean).
