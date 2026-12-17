# Ratón, Leonas, Cigarras y Vicuñas · Error uniforme en la banda hasta el doble

17 de diciembre de 2026 · C233, B224 y A223 · [Giros](GIROS_MITAD.md) · [Evidencia](evidencia_margen_giro.txt)

Usar T(x)=x/2 en pares, (3x+1)/2 en impares positivos y el precio H(m) del primer techo que conecta el terminal m>1 con un entero menor en la red P,D,R,V. Sean X≥0 e Y≥2 enteros, h=1+⌊log₂ Y⌋. Poner

    R(Y,X) = #{m>X terminales con H(m)≤Y y H(m)<2m}.

Para λ la ley por activación del [precio relativo](RAZON_PRECIO.md), vale uniformemente

    |R(Y,X) − (1/24) Σ_{q<2} λ(q) (Y−qX)₊| ≤ 12h³.

Así, para 1≤X≤M≤2X, K=M/X, el número de mínimos hasta X bajo M cumple

    N(X,M)−E(M) = X f(K) + O(log³(2X)),
    f(K) = [2−K + Σ_{q<2} λ(q)(K−q)₊]/24.

E(M) es el número de [cierres](CIERRE_TECHO.md). El error no lo absorbe. En efecto, N−E es U(X)−⌊(M+7)/24⌋+R(M,X) porque una pérdida con m>X y H(m)≤M ya cumple H(m)<2m. Aquí U(X)=X/12+O(log(2X)) por [valoración binaria](RANGO_PRECIO.md). En el extremo,

    0,016376330195670991341542065490 < f(2) < 0,016376330195670991341542065491.

Es también el límite de N(X,2X)/X, pues [E(M)=o(M)](SUMA_PERIODOS.md). En cualquier intervalo cerrado interior a [1,2) hay sólo un número finito de quiebres. Se acumulan en 2.

## Prueba del error

Comparar los recorridos exactos con el modelo que en cada paso usa la posición ideal s para decidir el lado del [giro](GIROS_MITAD.md), manteniendo los tests de residuos sobre el entero x. Sea c=24n+17. En el paso j, la condición de llegar en el modelo es una sola clase de n módulo D. A la izquierda D=3ʲ y a la derecha D se multiplica por 4 u 8 desde 1. La posición ideal s=a/b tiene b=3D o 4D respectivamente. Las fórmulas afines tienen sentido en toda la clase aunque el término constante sea negativo.

**Comparaciones geométricas.** Mientras se tiene la misma historia,

    |x−s c| ≤ 2(j+1)s.

En efecto al dividir el error por s sólo se añade el desplazamiento de cada transformación dividido por la nueva posición. Su valor absoluto es menor que dos. [ErrorGiros](ErrorGiros.lean) cubre las dos bases y las cuatro transformaciones. A la izquierda se compara 4x+2 con 3c. Un cambio de lado implica c≤10(j+1)b, porque |4s−3|≥1/b. A la derecha se compara 3x+3 con 2c y resulta c≤9(j+1)b. [MargenGiro](MargenGiro.lean) formaliza ambos márgenes.

En cada caso el primer fallo exige c≤36(j+1)D. Los precios en la clase están separados por 24D. Se pierden como máximo 3(j+1) índices por rama y paso. Para j<h, el total no supera 3h(h+1).

**Truncación.** Detener cada rama tras h posiciones. Los que continúan pertenecen a una clase por rama con módulo al menos 2ʰ>Y. Hay a lo sumo dos índices reales pendientes. Para las paradas o escapes de la derecha usar sólo valoraciones r<h. Esto cubre toda llegada real que aún coincide con el modelo porque x+1≤c≤Y. En el modelo ideal la masa descartada por valoraciones es como máximo (Σ4^(−j))2^(1−h), sumando sobre j≥0. Junto con las dos continuaciones pendientes cuesta menos de 5/2ʰ. En la predicción de R su coste es menor que 1.

**Cortes y coincidencias.** Dos mínimos positivos iguales de las dos ramas anulan la pérdida. Para cada par de posiciones la igualdad sólo puede darse en un n, ya que las pendientes son distintas. Son a lo sumo h² índices. En una parada de mínimo positivo se compara cada vértice con X. La diferencia respecto de la comparación ideal sólo puede aparecer cuando |s c−X|≤2h. El intervalo de precios tiene longitud a lo sumo 8h y contiene a lo sumo 2h precios. Hay dos ramas y h posiciones, luego el coste es a lo sumo 4h². Los vértices intermedios omitidos en la derecha son mayores que el anterior y no se necesitan.

**Redondeo.** En cada paso de la izquierda hay a lo sumo dos clases de parada o escape. En la derecha, para cada r<h hay a lo sumo dos clases según F módulo 4. La intersección de las decisiones por el teorema chino da a lo sumo 4h³ clases. Para cada una con máximo ideal z>0, imponer X/z<c≤Y cuesta como máximo una unidad de error respecto de la longitud positiva dividida por 24 veces su módulo. La suma ideal es precisamente la versión truncada del término de λ. En total,

    3h(h+1) + 2 + 1 + h² + 4h² + 4h³ ≤ 12h³     (h≥2).

El [control](control_margen_giro.py) verifica todos los cortes enteros X para nueve techos. Basta mirar a ambos lados de cada escalón de R y en cero porque la predicción es decreciente. Para Y=4800000 la diferencia es a lo sumo 15,210 unidades. La cota universal es escrita, con las desigualdades locales indicadas en Lean. El intervalo de f(2) se calcula con 90 pasos y el margen de la masa pendiente.
