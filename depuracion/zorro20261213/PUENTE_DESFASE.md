# Ratón, Cigarras y Vicuñas · El desfase necesario para conectar dos grupos

17 de diciembre de 2026 · C251, B242 y A241 · [Plazos](PLAZO_SESGADO.md) · [Relojes](RELOJ_SESGADO.md) · [Cadenas](TRES_RAMAS.md#cómo-leer-b237-si-se-introducen-otros-orígenes) · [Lean](PuenteDesfase.lean)

**Un solo intermediario, por grande que sea su valor inicial, no basta si entre sus dos contactos transcurren a lo sumo ⌊2,15h⌋ pasos de T y los contactos exteriores están dentro de los plazos de base.** Con dos intermediarios de plazos locales ≤H, el primero debe avanzar y el segundo retroceder hasta el enlace central. Para X frente a cualquiera de los otros dos grupos, cada uno debe aportar más de ⌊0,117h⌋ pasos. La orientación se lee al recorrer la cadena desde un extremo al otro.

## Qué se cuenta

Trabajamos en los positivos con T(x)=x/2 para x par y T(x)=(3x+1)/2 para x impar, continuando después del 1. Se admiten fechas distintas desde cero y se incluyen los extremos del plazo. El peso wᵢ(x) cuenta los impares antes de la fecha i. Los pasos aquí son pasos de T, incluso en los tramos en que ambas paridades concuerdan.

Se mantienen la población, la condición directa y los visitantes de [B241](PLAZO_SESGADO.md#parámetros-y-resultado). Para h=5n, n entero positivo, 0≤u≤9/40000 real fijo y F≥0 entero fijo,

    s=⌈2h/125⌉,    r=⌊3(h+5)/200⌋+1,    H=⌊122(h+5)/125⌋+1,
    Hᵤ=H+⌊uh⌋,    B=H+⌊9h/40000⌋+F+1,    R=B−s,    U=⌊2,15h⌋,
    16·2ʰ≤24t+19<32·2ʰ,    3^(r+4)∣t,
    z=9t+8=2ˢv,    v impar,    X=3ˢv−1,    2³⁰∣X+2.

Aquí R mide tiempo desde la alineación. El conjunto de posibles visitantes sigue siendo el de [A231](CRUCE_SIETE.md#a231--eliminar-también-el-relevo). Ningún extremo de un índice de ese conjunto menor que K₀ alcanza un sitio de u_{K₀} hasta Hᵤ−1 con ≤bₕ impares. La fecha del visitante es libre. Esta condición se conserva **sólo** para los blancos de B241.

Poner uᵢ=9i+7, yᵢ=81i+64. Para 0≤d≤s−7 sean a=s−d−1, m=3ᵈz/2^(d+7), K=64m−1 y L_d=384m−2. En la tabla cada origen es de la forma 2^α·3^β·v−c. Su fecha relativa en el instante i es i−α, que puede ser negativa. El plazo de base desde ese origen es α+R.

| Grupo | Origen | α | β | c | Plazo de base |
|---|---|---:|---:|---:|---:|
| X | uₜ | s | 0 | 1 | B |
| X | u_K | a | d+2 | 2 | B−d−1 |
| Y | yₜ | s | 2 | 8 | B |
| Y | u_{L_d} | a+1 | d+3 | 11 | B−d |
| Z | y_K | a | d+4 | 17 | B−d−1 |
| Z | y_{L_d} | a+1 | d+5 | 98 | B−d |

En la alineación se obtienen respectivamente X, Y=3^(s−1)v−1 y Zₐ=3^(s+3−eₐ)v−gₐ. Aquí gₐ=|Tᵃ(−17)| al extender la fórmula a enteros y eₐ cuenta las entradas pares de esa trayectoria en a pasos. Su ciclo da eₐ=4a/11+O(1). Véanse las [identidades de C242](SALIDA_CRUCE.md#c242--controlar-en-conjunto-la-salida-de-17).

**Parejas comparadas y margen D.** Los índices de una pareja pueden ser distintos. No se exige separación dentro de un grupo.

- Para X frente a Y o Z se admiten **todas** las rutas 0≤d≤s−7 en cada extremo y se toma D=⌊117h/1000⌋.
- Para Y frente a Z, la ruta de Y sigue libre. La de Z debe cumplir d≤d₀=⌊h/1250⌋ y se toma D=D(d)=⌊h/10000⌋+⌊4(d₀−d)/11⌋.

Sean P=α₁+R, Q=α₂+R los dos plazos de base. El resultado de B242 es la ausencia simultánea de encuentros en la unión de dos rectángulos,

    i≤P+U,   j≤Q+U,   y además (i≤P+D o j≤Q+D).                 (1)

El número de t que satisfacen las condiciones de B241 y esta exclusión para todas las parejas indicadas sigue siendo Θ(2^(E(η)h)/√h) para h=5n grande, uniformemente para los enteros 0≤bₕ≤r+1. Con L=log₂3, η=0,976+u, p=(η/L−0,016)/(η−0,016) y H₂ la entropía binaria, E(η)=1−η−0,015L+(η−0,016)H₂(p). Se construye una subfamilia del mismo orden. No se afirma que cada t contado anteriormente cumpla (1).

## C251 · Controlar la altura antes de aplicar la separación logarítmica

### Cómo se obtienen los márgenes

Usar la capa de peso fijo y las continuaciones equiprobables de [C250](PLAZO_SESGADO.md#c250--prolongar-con-bits-equiprobables-tras-la-capa-de-peso-fijo). El tramo libre inicial desde X, después de treinta pasos fijados, tiene longitud M=Hᵤ−s−30=(η−0,016)h+O(1). En él se parte de bits independientes de X con probabilidad p de impar, condicionados al peso ⌈Hᵤ/L⌉−s−29+C para un entero C grande fijo. En los B−Hᵤ pasos finales se usan bits libres equiprobables.

En la parte conservada no hay primer cero en las comparaciones de X con Y y con **cada** Zₐ durante los M pasos. Para dos trayectorias a la misma fecha relativa, el nivel J es la diferencia de los exponentes totales β+wᵢ de la tabla, tomando primero el de X. Escribimos Nₖ para la cuenta de discordancias en k pasos del tramo libre inicial. Recuperar el coeficiente de [B240](RELOJ_SESGADO.md#b240--cobrar-las-estancias-al-cambiar-de-nivel) anterior al redondeo,

    ε=1127/49850,     |2Nₖ−k|≤εk+o(h),
    J(30+k)−J(30)=(2p−1)Nₖ+o(h),       0≤k≤M.

Estas estimaciones valen simultáneamente para todos los Zₐ y para Y salvo o(1) en la capa. En efecto antes de condicionar cada fallo cuesta o(h⁻³), hay O(h) comparaciones y el condicionamiento cuesta O(√h). También exigimos que los pesos de X en todos esos prefijos difieran de pk en o(h), por la misma cota de sumas centradas con tolerancia h^(4/5). Las extensiones equiprobables cambian cada nivel en o(h) uniformemente hasta R, por el argumento de C250, ahora aplicado a todos los O(h) niveles con X. Todas estas restricciones juntas conservan una fracción positiva de la capa y, en cada palabra buena, una fracción 1−o(1) de las prolongaciones.

Por 0,62477<p<0,62479 y 0,960≤η−0,016≤0,960225, la ganancia final de cada nivel con X dividida por h queda entre los límites siguientes, salvo o(1),

    0,24954 · (1−ε)/2 · 0,960 = 1823750613/15578125000 > 0,117,
    (1/4) · (1+ε)/2 · 0,960225 = 1957975593/15952000000 < 0,123.

El límite superior vale en cada prefijo desde la fecha relativa 30. Los niveles iniciales son 1 y eₐ−3. Los treinta pasos cambian ambos en O(1). Para Y frente a Zₐ se restan las dos comparaciones con el mismo X. El nivel inicial eₐ−4 puede perder a lo sumo (2p−1)εM+o(h), incluidos el prefijo y la prolongación. En la última ruta retenida el margen por h es al menos

    (4/11)(0,016−0,0008) − (1/4)·ε·0,960225 − o(1)
      = 8784427/87736000000 − o(1) > 1/10000

para h suficientemente grande. Para d menor se añade 4(d₀−d)/11 al margen en unidades de pasos, salvo O(1) de redondeo. En consecuencia, a fecha relativa R cada nivel orientado X frente a Y o Z, o bien Y frente a Z en las rutas indicadas, es estrictamente mayor que su D. En el último caso D≤0,001h.

### El tamaño de los sitios

Hasta la fecha relativa R, en la trayectoria alineada X y tras los treinta pasos fijos, el logaritmo binario de la altura es al menos

    h + (L−1)s + (Lp−1)k − o(h),       0≤k≤M,

por el producto de pendientes y la cota de pesos. El coeficiente de k es negativo y en M la expresión es h−o(h) por la elección de p. En la extensión posterior se pierde a lo sumo B−Hᵤ≤0,000225h+O(1) en logaritmo binario. El prefijo fijo y los orígenes X antes de la alineación también cumplen la cota inferior (0,999775−o(1))h. En efecto uₜ tiene s impares iniciales y T(u_K)=T^(d+2)(uₜ).

Para Y y Z después de la alineación se aplica **la cota inferior por el producto de sus propias pendientes**. En cada fecha relativa el exponente total es el de X menos un nivel ≤(0,006+0,123)h+o(h) porque eₐ≤4s/11+O(1). Para un origen de la tabla, reemplazar el valor inicial por 2^α·3^β·v en el logaritmo de ese producto cuesta O(2^(−h)), uniformemente en d. Antes de la alineación bastan el tamaño inicial ≥2^(h−O(1)) y a lo sumo s divisiones por dos. Así el coeficiente inferior para Y y Z es

    0,999775 − 1,585·(0,006+0,123) = 0,79531 > 0,795.

Fijamos por tanto A_X=0,999 y A_Y=A_Z=0,795. Hasta el plazo de base incluido, cada sitio de un grupo G tiene logaritmo binario al menos A_G h para h suficientemente grande.

### Una caída no deja tiempo para volver

Supongamos un encuentro dentro de (1). Llamar corto a un lado dentro de su plazo de base más D, y largo al otro. Usar δ=0,117 en las comparaciones con X y δ=0,001 en las demás. Todo el camino corto tiene logaritmo binario ≥(A_corto−δ)h, pues T(x)≥x/2.

Fijar κ=0,0001. Si el camino largo visita un sitio x≤2^(κh), necesita al menos (A_largo−κ)h pasos después de su plazo de base para caer hasta él. Para volver desde x a la altura del encuentro, en l pasos se tiene Tˡ(x)+1≤(3/2)ˡ(x+1), por inducción. El coeficiente superior del logaritmo binario al volver es entonces, salvo O(1/h),

    κ + 0,585·(2,15−A_largo+κ).

La tabla muestra el margen **antes** de añadir 1,585κ a ese límite. Es positivo incluso después de añadirlo.

| Corto | Largo | A_corto−δ−0,585·(2,15−A_largo) |
|---|---|---:|
| X | Y o Z | 3573/40000 |
| Y o Z | X | 933/200000 |
| Y o Z | Z o Y | 53/40000 |

Tal retorno es imposible. Los dos caminos hasta la igualdad permanecen por encima de 2^(κh), incluido el valor final.

### Rigidez de los dos relojes

Aplicamos el argumento de [dos relojes a gran altura](DOS_RELOJES_CUARTO.md) a todos los orígenes de la tabla. En cada paso impar desde x, el logaritmo real añade ln(1+1/(3x))≤1/(3x) además del logaritmo de la pendiente. El término inicial −c contribuye O(2^(−h)). Si los dos valores finales coinciden, al cancelar ln v queda

    |[(i−α₁)−(j−α₂)] ln 2 − [(β₁+wᵢ)−(β₂+wⱼ)] ln 3|
        ≤ O(h·2^(−κh)).

Ambos coeficientes son enteros O(h) uniformemente en las rutas. Por el [teorema de Baker y Wüstholz, en F. Beukers, teorema 5.2.3](https://webspace.science.uu.nl/~beuke106/diophantine/LinearForms.pdf#page=2), una forma no nula para las bases fijas 2 y 3 tiene valor absoluto al menos una potencia inversa de h para h grande. Por tanto la forma se anula. La factorización única da

    i−α₁=j−α₂,      β₁+wᵢ=β₂+wⱼ.                             (2)

No se usa ninguna conjetura sobre el destino de las órbitas. La estimación externa es asintótica en esta aplicación.

## B242 · Gastar el margen de los niveles después del último bit elegido

Por (2), un encuentro en (1) ocurriría a igual fecha relativa τ≤R+D. Si τ<0, se prolongaría el mismo número de pasos en ambos lados hasta τ=0. Si τ≥0, se exige además el empate de los exponentes totales en τ.

1. Desde 0 hasta 30, para las comparaciones con X se usa la [lista exacta de C242](SALIDA_CRUCE.md#c242--controlar-en-conjunto-la-salida-de-17). En las rutas con a pequeño puede haber empate de exponentes, pero los términos independientes difieren en cada empate. Para Y frente a Z en las rutas retenidas, eₐ−4−30>0 para h grande.
2. De 30 a Hᵤ−s los niveles con X se mantienen positivos por la selección de la capa. La cota uniforme de C251 mantiene positivos los de Y frente a Z en sus rutas. De Hᵤ−s a R el cambio es o(h) y se dispone de márgenes lineales.
3. En R el nivel es mayor que D. Un nuevo paso puede reducirlo a lo sumo en uno, sea cual sea la continuación de las paridades. No puede anularse hasta R+D inclusive.

Así se excluye (1) sin asignar **ningún bit más** a los representantes de la clase módulo 2ᴮ. La coincidencia de relojes impuesta por (2) permite gastar el margen una sola vez, aunque uno de los plazos tenga U pasos adicionales.

La cuenta inferior de B241 no pierde su orden. En la construcción se conservan una fracción positiva de la capa de peso fijo y una fracción 1−o(1) de cada conjunto de extensiones. La cifra de representantes por extensión sigue siendo (2/3)·2^(h−B)·3^(−r−4)+O(1) antes de los descartes polinómicos de B241. La superior sólo usa los visitantes con presupuesto cero. Por inclusión entre presupuestos se conserva la uniformidad. La separación directa alcanza las fechas siguientes.

| Parejas exigidas a la vez | Última fecha común garantizada desde cada origen |
|---|---|
| uₜ frente a yₜ | B+⌊0,117h⌋ ≥ ⌊1,093h⌋ |
| Todo X frente a todo Y y todo Z, incluidas las últimas rutas d=s−7 | B−s+6+⌊0,117h⌋ ≥ ⌊1,077h⌋ |
| Tres grupos con 0≤d≤⌊9h/20000⌋ | H |
| Tres grupos con 0≤d≤⌊h/5000⌋ | H+⌊h/3000⌋ |

En las dos últimas filas, si el último índice es m, el peor plazo de base es B−m−1 y el menor margen corresponde a D(m). La mejora sobre H tiene coeficiente inferior

    9/40000 − m/h + 1/10000 + (4/11)(1/1250−m/h) + O(1/h).

Para m/h≤9/20000 la parte constante es al menos 1/440000 y para m/h≤1/5000 supera 1/3000. Las dos filas se refieren a los cruces entre las tres uniones de sitios. No se exige que dos ramas Z sean disjuntas entre sí. En particular, **el plazo del blanco de los visitantes sigue en Hᵤ−1** aunque para el par original se supere h.

## A241 · Medir los dos tramos hasta el máximo de los contactos

Para cualquier pareja admitida, tomar una cadena desde x hasta y con m intermediarios positivos. Un enlace significa una igualdad de valores de T, con dos fechas locales que pueden diferir. No se imponen otras hipótesis a los intermediarios. Pueden repetirse y sus órbitas pueden volver al mismo sitio. Sean i la fecha del primer contacto en x y j la del último en y. Para el intermediario k, leído de x a y, anotar la fecha de entrada lₖ y la de salida rₖ. El desplazamiento rₖ−lₖ es **firmado**. Si es negativo, el argumento sólo usa las dos igualdades certificadas, sin invertir T.

Definir las fechas de enlace en un mismo reloj y sus distancias al máximo,

    S₀=0,    Sₖ=∑_{t=1}^k (rₜ−lₜ),    M*=max_{0≤k≤m} Sₖ,
    e=M*,    f=M*−Sₘ.

Prolongar cada enlace k en M*−Sₖ pasos es legítimo y da la misma fecha en cada intermediario desde sus dos contactos. Por transitividad,

    T^(i+e)(x)=T^(j+f)(y).

Además e≤∑max(rₖ−lₖ,0) y f≤∑max(lₖ−rₖ,0). La primera desigualdad usa el prefijo hasta un máximo y la segunda el sufijo desde allí. Es la [prolongación de Tres Ramas](TRES_RAMAS.md#cómo-leer-b237-si-se-introducen-otros-orígenes) con el máximo calculado a partir de los contactos.

Por (1), **si i+e≤P+U y j+f≤Q+U, entonces**

    e > D+(P−i),        f > D+(Q−j).                            (3)

En particular para i≤P, j≤Q y e,f≤U, ambos lados deben aportar más de D pasos. El máximo tiene que ser estrictamente interior. Las cotas siguen siendo necesarias con cualquier número de intermediarios.

**Un intermediario.** Uno de e,f vale cero y el otro es |r₁−l₁|. Bajo los plazos de base en los extremos, un intervalo de longitud ≤U es imposible, aunque las dos fechas del intermediario sean enormes. También se excluye una cadena monótona con desplazamiento total en valor absoluto ≤U.

**Dos intermediarios.** Si sus cuatro fechas locales son ≤H, entonces e,f≤2H≤U para h grande. Bajo los plazos de base, el máximo sólo puede estar en S₁. Se necesita

    r₁−l₁ > D+(P−i),        l₂−r₂ > D+(Q−j).

El primer intermediario avanza desde el encuentro con x hasta el contacto central y el segundo avanza desde el encuentro con y hasta ese mismo contacto. Si se recorre la cadena de x a y, el signo cambia de positivo a negativo. Estas dos desigualdades son necesarias. No garantizan que los contactos existan.

**Ejemplo de la orientación.** Fuera de la población asintótica, tomar P=Q=1, D=0, U=8. Los extremos 14 y 29 y los intermediarios 9 y 19 dan estos contactos.

| Enlace | Primer lado | Segundo lado | Sitio |
|---|---|---|---:|
| Exterior izquierdo | T¹(14) | T²(9) | 7 |
| Central | T³(9) | T⁴(19) | 11 |
| Exterior derecho | T²(19) | T¹(29) | 44 |

El primer intermediario va de la fecha 2 a la 3 y el segundo de la 4 a la 2. Las fechas de enlace relativas al primero son 0, 1, −1. Las distancias hasta el máximo son 1 y 2. Así T²(14)=T³(29)=11, aunque ninguno de los dos extremos en sus fechas 0 o 1 toca al otro hasta la 9. Lean comprueba el corte y la cadena en `ejemploCorte` y `ejemploCamino`.

**Con el mismo plazo H en todos los extremos.** Si i,j≤H, se puede exceder el plazo de base a lo sumo en s. Para dos intermediarios con fechas locales ≤H sigue valiendo la hipótesis de (3), pues 2H+s≤U para h grande. Entre X y cualquiera de los otros grupos se necesitan en ambos sentidos más de ⌊0,101h⌋ pasos, usando P,Q≥B−s+6 y D=⌊0,117h⌋. Para los tres grupos hasta d≤⌊h/5000⌋ se necesitan más de ⌊h/3000⌋ por lado. Tampoco puede bastar un solo intermediario con intervalo ≤⌊2,13h⌋ para las parejas de esas dos familias, ya que ⌊2,13h⌋+s≤U y ambos plazos de base más D alcanzan H.

**Límite.** Para plazos arbitrarios la reunión de los extremos sigue abierta. Queda estudiar si un enlace central entre dos intermediarios admisibles puede reunir los dos excesos de (3) sin violar las restricciones de índices y peso del visitante. En particular las desigualdades de fechas por sí solas no controlan cuántos impares paga cada lado. Posteriormente [A242](PESO_PUENTE.md) acota los impares de ambos tramos para X frente a Y y Z.

## Comprobaciones

[PuenteDesfase.lean](PuenteDesfase.lean) prueba las desigualdades de bajada y retorno, la deducción de (1) a partir de (2), la exclusión previa y el margen, los redondeos de los dos plazos comunes para h≥2000000, la prolongación de una cadena con los dos desplazamientos, sus cotas por las variaciones positiva y negativa, la consecuencia de (1) para uno o dos intermediarios y las comparaciones enteras indicadas. Al anteponer un contacto con fechas l y r, los nuevos excesos desde los extremos son max(0,r+e−l) y f+max(0,l−r−e). Esta recurrencia usa sólo naturales. [Versión y axiomas](evidencia_lean_puente_desfase.txt). El umbral 2000000 sólo se refiere a los redondeos. El corte (1) es una hipótesis de los lemas Lean sobre cadenas. Su demostración escrita utiliza la tabla externa de C249, las estimaciones de probabilidad y el teorema sobre logaritmos citado en C251.

El [control independiente](control_puente_desfase.py) comprueba las fracciones y recorre 264000 residuos de h=5n en un intervalo de longitud 1320000 para las dos últimas filas de B242. Recorre también las 52 rutas K y L de cuatro valores de h y verifica las seis fórmulas iniciales y los sitios de alineación. Estos representantes se eligieron por congruencias y no se presupone que pertenezcan a la capa buena.

Para el máximo se contrastan las sumas de prefijos con la recurrencia de Lean en las 137257 secuencias de longitud 0 a 6 y saltos de −3 a 3. Por separado se enumeran contactos reales de T desde los orígenes 1 a 40, con los dos extremos hasta la fecha 1 y los intermediarios hasta la 4. Se incluyen el ciclo de 1 y las repeticiones. De 177790 cadenas orientadas de dos intermediarios, 2970 cumplen el corte de ensayo P=Q=1, D=0 y U=8. En todas ellas se verifica la exigencia de máximo interior. Son controles de la deducción finita, sin extrapolar los conteos a la población asintótica.

```sh
python3 -B control_puente_desfase.py --alturas 500 1000 1250 2000 --salto 3 --longitud 6 --origenes 40 --plazo 4
```

[Resultados reproducibles](evidencia_puente_desfase.txt).
