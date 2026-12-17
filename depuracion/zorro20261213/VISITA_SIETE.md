# Ratón, Leonas, Cigarras y Vicuñas · El menor visitante de 9t+7 y los índices anteriores

17 de diciembre de 2026 · C239, B230 y A229 · [Vecinos](VECINAS_LAZO.md) · [Regla de 23](COLA_LAZOS.md#objetivo-por-bloques-de-razón-32) · [Control](evidencia_visita_siete.txt)

**Hay demasiados pendientes para la regla de 23 si se exige contacto directo en los plazos de esta nota.** La obstrucción incluye todos los índices anteriores, aun si se conceden de una vez sus reuniones. Un contacto posterior, una cadena que use otros orígenes o una prueba que cuente directamente las separaciones permanentes siguen siendo posibilidades.

Para positivos, T divide por dos el par y lleva el impar a (3x+1)/2. Se continúa después de 1. Escribir wⱼ(A) para el número de entradas impares antes de aplicar j pasos desde A. Sea t≥0 entero y poner

    q=24t+19,     uₜ=9t+7,     yₜ=9uₜ+1=81t+64.

En cinco pasos 4q−2 y 4q−1 dan uₜ e yₜ. En lo que sigue u=uₜ e y=yₜ. Los dos relojes son independientes y pueden valer cero.

## C239 Mínimo exacto durante la racha

Sean i,j,r≥0 enteros, 3ʳ divisor de t y 2ⁱ divisor de u+1. Si Tʲ(A)=Tⁱ(u) con wⱼ(A)≤i+r+2, entonces

    (A,j)=(u,i)    o    A≥12t+9.

El mínimo distinto **se alcanza** para todo i admisible, pues 12t+9 → 2u → u y se usan i+1 impares en i+2 pasos. La condición binaria equivale a empezar por i impares, como se ve iterando 2(T(x)+1)=3(x+1) en impares y usando que 2 y 3 son coprimos. No hay tope de pasos pares.

Sea u+1=2ⁱv. Si j<i, entonces Tⁱ(u)+1=(3/2)ⁱ(u+1) y Tʲ(A)+1≤(3/2)ʲ(A+1), de donde A+1≥3(u+1)/2. Para j=d+i, refinar la [forma de entrada](ENTRADA_MENOR.md) en los últimos i pasos. Se obtiene

    Tᵈ(A)+M=Q(u+1),   Q=3ᵉ,   e=i−wᵢ(Tᵈ(A)),
    (Q,M)=(1,1), (3,2) o bien Q≥9, 1≤M≤Q/2.

Al deshacer un paso par se pasa de (Q,M) a (3Q,2M). En uno impar se pasa a (Q,(2M+1)/3) y sólo se admiten enteros. Esto prueba por inducción la forma y la cuenta de e, partiendo de (1,1) y Tⁱ(u)+1=3ⁱv.

Para w=w_d(A) se tiene w≤r+2+e. Así 9Qt=3ʷn con n natural. De Tᵈ(A)=8Q−M+3ʷn se deduce

    A=B+2ᵈn,   Tᵈ(B)=8Q−M,   w_d(B)=w.

En efecto, al retroceder un paso par se dobla la diferencia y en uno impar se multiplica por 2/3. Hay una potencia de tres disponible por cada impar pendiente. Desde el sitio positivo 8Q−M las mismas inversas son enteras, positivas y de la paridad requerida.

Los destinos posibles son 7, 22 o al menos 68. El conjunto {1,2,3,4,5,6,8,10,11,13,17,20,26} es estable bajo T. Además 9 → 14 → 7 → 11. Por tanto, si B<10 sólo caben B=7 con d=0 y B=9 con d=2, ambos con Q=1. Dan A=u y A=12t+9 respectivamente. Para B≥10,

    11·3ʷ ≤ (B+1)3ʷ ≤ 2ᵈ(Tᵈ(B)+1) ≤ 2ᵈ·8Q.

La cota central se itera paso a paso, con igualdad en impares. Multiplicar por n y cancelar Q da 99t≤8·2ᵈn, suficiente. [VisitaSiete.minimo y alcanza](VisitaSiete.lean) formalizan el resultado, incluidos i=0 y t=0.

## B230 También se excluye el extremo derecho

Con la condición más fuerte 3^(r+4) divisor de t, **ningún yₖ con 0≤k≤t** alcanza Tⁱ(u) con el mismo presupuesto de impares. Para los uₖ con k<t ya basta C239.

Si j<i, aplicar la forma en j pasos, ahora con A+M=QL y L=2ʲ3^(i−j)v≥u+1 divisible por tres. Con Q=1 resulta A≡2 mod 3 y con Q=3, A≡7 mod 9. Ambos excluyen yₖ≡1 mod 9. Con Q≥9 sale A≥9(L−1)≥9u y, por integridad y M≤Q/2, de hecho A≥9u+5>y.

Si j≥i, en la prueba anterior 81 divide n. Por tanto B≡64 mod 81. El único candidato menor que 145 es 64. Su camino 64 → 32 → 16 → 8 entra en el conjunto estable sin tocar un destino. Para B≥145 basta usar 72 en vez de 11 en la última desigualdad. Da 2ᵈn≥81t y A>y. Véase [AnterioresSiete.excluye](AnterioresSiete.lean).

La congruencia tiene una función real. Sin las cuatro cifras adicionales, t=1 y r=0 admiten T²(y₀)=16=u₁. Tampoco se puede suprimir el presupuesto de C239 en general. T¹¹(191)=205=u₂₂ con siete impares. Estos ejemplos no fijan el presupuesto máximo para cada t.

## A229 Muchos índices sin contacto

Poner h=5n, N=2ʰ=32ⁿ, H=⌊122h/125⌋, r=⌊3h/200⌋, s=⌈2h/125⌉. Para **todo n suficientemente grande** hay al menos 2^(0,912h) valores distintos de q en [16N,32N) que satisfacen simultáneamente lo siguiente.

1. Tⁱ(u)≠Tʲ(y) para 0≤i,j≤H.
2. Ningún Tⁱ(u) con 0≤i≤H es alcanzado desde A<u ni desde ningún yₖ con k<t mediante un camino con wⱼ(A)≤r+2.
3. En ese mismo presupuesto el menor visitante distinto de u de todo el prefijo es 12t+9. Se alcanza ya en i=0. El propio u no baja de sí mismo en el prefijo.

### Palabras con representantes reales

Imponer 3^(r+4) divisor de t. Cada palabra de H paridades de u fija una clase de t módulo 2ᴴ. En efecto, variar t en 2ⁱ conserva las primeras i paridades y cambia Tⁱ(u) en el impar 9·3^(wᵢ(u)). Esto elige el bit siguiente de modo único. Las H paridades de y quedan determinadas también, al ser y afín en t. Por coprimalidad, cada palabra tiene al menos

    (2/3)·2^(h−H)·3^(−r−4) − 1

representantes en el intervalo de q. La longitud del intervalo de t es 16N/24. El exponente por h de la cantidad principal es mayor que 9/40000 porque 3²⁰⁰<2³¹⁷.

Fijar los s primeros bits impares. En los restantes H−s usar una ley auxiliar independiente con probabilidad p=631/1000 de impar. Es una ley de conteo para u. No se supone independencia entre las dos órbitas.

### Dos relojes

Sea Jᵢ=wᵢ(u)−2−wᵢ(y). De u+1=2ˢv se tiene y=9·2ˢv−8. Sus primeras tres entradas son pares y las s−3 siguientes impares. J empieza en −2,−1,0 y vale 1 desde la fecha 3 hasta s. En la fecha 2 se tiene T²(u)=T²(y)+1. En s se cumple Tˢ(u)=3Tˢ(y)+2.

Desde s hasta tocar cero, en cada fecha se cumple Tⁱ(u)=3^Jᵢ Tⁱ(y)+b con b entero. También se ve restando las dos fórmulas afines. Si b es par, las paridades coinciden y J se conserva. Si b es impar, hay discordancia y J sube con p o baja con 1−p. La paridad de b se conoce antes de leer el bit de u, pues b depende sólo de los prefijos hasta ese momento. En particular, para ρ=(1−p)/p, la media de ρ^J, congelando al tocar cero, se conserva por pρ+(1−p)/ρ=1. La masa que toca cero hasta H es a lo sumo ρ. Queda al menos 262/631. El teorema [AnterioresSiete.masa](AnterioresSiete.lean) certifica la cuenta en cualquier árbol finito con estas transiciones. En unidades de 1000ⁿ, para n bits pendientes y nivel j la masa perdida m satisface 631ʲm≤369ʲ·1000ⁿ. Se permite que los subárboles difieran incluso en concordancia.

En cada palabra retenida, para cualquier par i,j≤H, las pendientes respecto de t son 9·3^(wᵢ(u))/2ⁱ y 81·3^(wⱼ(y))/2ʲ. Si son iguales, necesariamente i=j y Jᵢ=0. Sólo puede pasar en 2 y allí hay diferencia uno. Si son distintas hay a lo sumo un t con esa igualdad física. Basta quitar (H+1)² representantes por palabra, despreciables ante la cantidad exponencial disponible. Esto incluye encuentros con distinto número de pasos.

### Altura del mismo origen y cuenta

Salvo una masa que tiende a cero, simultáneamente para s≤i≤H,

    |wᵢ(u)−s−p(i−s)| ≤ h^(4/5).

En una malla de separación ⌊h^(3/4)⌋ que incluya H, la varianza en cada punto es ≤h. La desigualdad de Chebyshev con la mitad de la tolerancia cuesta en total O(h^(1/4+1−8/5)). Entre puntos el error varía a lo sumo la separación. Por tanto la intersección con las palabras retenidas sigue teniendo masa acotada por debajo por una constante positiva.

Para i≥s se tiene Tⁱ(u)≥u·3^(wᵢ(u))/2ⁱ≥u(3/2)ˢ·3^(−h^(4/5)), pues 3⁶³¹>2¹⁰⁰⁰. Como s−r≥h/1000, para h grande esto excede (y+1)(3/2)^(r+2), que domina Tʲ(A)+1 para todo A≤y con wⱼ(A)≤r+2. Cada paso par reduce el valor más uno y cada impar lo multiplica por 3/2. Para i≤s sirven C239 y B230. Así se obtienen las tres propiedades **en los mismos t**.

Escribir H₂(p)=−p log₂ p−(1−p)log₂(1−p). Por el peso final, cada palabra retenida con la cota de desviación tiene masa a lo sumo 2^(−(H−s)H₂(p)+O(h^(4/5))). La desigualdad 1000^10000>2^9498·631^6310·369^3690 da H₂(p)>0,9498. Contando palabras y representantes distintos, el exponente inferior por h es al menos

    (120/125)·0,9498 + 9/40000 = 0,912033 > 0,912.

### Qué queda descartado

Considerar un método que necesite la reunión directa del punto 1 o un primer contacto del lado izquierdo con alguno de los caminos del punto 2. Puede conceder gratis todas las conexiones entre esos caminos. El prefijo de u queda aislado incluso así. Se permite comparar con cada uₖ e yₖ de índice k<t, también dentro del propio bloque. Se puede exigir además como alternativa la bajada de u por debajo de su origen, sin mejorar el resultado.

Para los vecinos originales se conserva la exclusión de reunión directa hasta H. Avanzar ambos relojes hasta que el menor marque al menos cinco y restar cinco deja ambos entre cero y H. Para un contacto con un extremo original de índice anterior, avanzar ambos hasta que los dos marquen al menos cinco y restar cinco en ambos. En el visitante bastaba imponer r+2 impares desde el origen, pues la porción hasta la fecha cinco se elimina y si su fecha anterior era menor que cinco quedan a lo sumo cuatro pasos después del ajuste. Vale para r≥2. Para un visitante arbitrario A<u sin reducir su origen basta reservar cinco impares adicionales, usando r−3 como presupuesto inicial.

En consecuencia Uₙ≥2^(0,912·5n) para ese tipo de método. Como 23²⁵<2¹¹⁴, es incompatible con Uₙ=O(23ⁿ), consecuencia de la [recurrencia suficiente](COLA_LAZOS.md#objetivo-por-bloques-de-razón-32). No se refuta la recurrencia para otros certificados. Tampoco se infiere que uno solo de estos pares siga separado con relojes libres. El [primer índice alternativo](RELEVO_SIETE.md) conserva los dos lados. Falta salir de esa cadena para volver a un índice menor sin presuponer la reunión.

## Reproducción

El argumento asintótico y su aplicación a los bloques son escritos. Lean 4.32.2 cubre los dos lemas locales, el riesgo en el árbol abstracto y las cuatro comparaciones enteras. El paso de las órbitas a ese árbol es escrito. El [control independiente](control_visita_siete.py) invierte caminos con todos los pasos pares permitidos. Si restan w impares, continuar desde z hasta un visitante ≤L exige (z+1)2ʷ≤(L+1)3ʷ. La poda conserva la igualdad. El programa verifica cada camino resultante hacia delante y contrasta la ley auxiliar en palabras completas. El [resultado finito](evidencia_visita_siete.txt) no estima la primera altura de validez de A229.

Desde esta carpeta con D temporal vacío,

    python3 -B control_visita_siete.py --radio 512 --cifras 5 --longitud 10 --racha 5 --libres 14
    python3 -B preparar_relevo.py --salida "$D/lean" AnterioresSiete
    (cd "$D/lean" && export LEAN_PATH=. && while read -r n; do lean -o "$n.olean" "$n.lean" || exit 1; done < orden.txt)
