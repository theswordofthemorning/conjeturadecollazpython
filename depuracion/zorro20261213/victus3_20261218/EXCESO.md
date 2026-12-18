# Cigarras y Vicuñas · Cuánto cuesta limitar las cifras ternarias

18 de diciembre de 2026 · [Reloj del socio](RELOJ_SOCIO.md) · [Selección de puentes](PUENTES.md) · [Perfil](PERFIL.md) · [Transferencia a intervalos](DESFASE.md)

## 1. Un error de orden exacto en las dos variables

Sea n=a+589824v un miembro de uno de los 6800 padres, v≥0. En positivos T divide por dos al par y hace (3n+1)/2 al impar. Se sigue después del 1. En la fecha j del origen, el centro z=Tʲn recibe visita si Tᵈm=z con 0<m<n. El ensayo 1 exige visita al centro desde j=0. El 3 empieza en j=16 y admite también visitas a ambos lados (z−c)/3 y 3z+c, c=z mod 3, permitiendo dos menores. La fecha Jₑ es la del primer éxito sin límite de reloj para el visitante. Un tiempo inexistente vale infinito.

En el ensayo Q, con Q entero ≥0, exigir d≤j+⌊λQ⌋ para cada visitante usado, con λ=log₂3. Escribir Jₑ,ᵠ para la primera fecha y dₑ,ᵠ(a,t) para la densidad relativa en el padre de Jₑ,ᵠ>t. Usar dₑ(a,t) para la supervivencia Jₑ>t. Con α=1/λ, p=1−α, β=p/α, ρ=2^(H₂(α)−1), F(t)=ρᵗ/(t+1)^(3/2), H₂ entropía binaria en bits, se cumple

    dₑ,ᵠ(a,t) − dₑ(a,t) ≍ F(t) F(⌊λQ⌋)                               (1)

**uniformemente en los padres, e∈{1,3}, t≥16 y Q≥0**. La cota inferior se alcanza en orden aun contando sólo los que ya tienen visita verdadera al centro en j=16. Es posible que la visita afín del corte 16 necesite más de Q cifras, y que ninguna de las otras fechas hasta t compense la pérdida. La relación (1) se refiere a medidas, no afirma que haya mejora en cada incremento de Q en uno.

En densidad bastan Q cifras ternarias de **n**, dos de ellas ya fijadas por el padre si Q≥2. Así, el q de [Cruce en 30](CRUCE30.md) se traduce en Q=q+2. El factor F(⌊λQ⌋) es comparable con (ρ^λ)ᵠ/(Q+1)^(3/2). Para el límite d≤j+L con L entero arbitrario se obtiene por monotonía el error ≍F(t)F(L). El orden en L mejora la cota unilateral (5) de [Ventana](VENTANA.md). No se estiman aquí las constantes para sustituir los censos pequeños.

La prueba es escrita. Para la cota superior se parte la inversión en el número de impares del origen corregido por el sitio. Para la inferior se elige una distribución ternaria distinta en un tramo acotado de cifras que crece con Q. Esta distribución permite fabricar una visita al centro y, al mismo tiempo, evitar visitas de reloj más corto en todas las fechas.

## 2. Cifra, reloj y primera parte de una inversión

Trabajar en el modelo de [Separación, §1](SEPARACION.md#1-el-ensayo). Los bits del origen son independientes, de probabilidad α de impar en la ley inclinada P*. Se incluye el prefijo de 16 bits como condición, sin renormalizar. Las cifras ternarias de n después de las primeras dos son uniformes e independientes. Salvo indicación contraria las probabilidades ponderadas de palabras son de esta ley. Al pasar a la densidad del padre en una palabra de t letras se multiplica por 2¹⁶ρᵗβ^(Sₜ), donde Sᵢ=wᵢ−αi y wᵢ cuenta impares en las primeras i letras.

A fecha j escribir w=wⱼ, x=Sⱼ, y z=3ˣ(n+q_U). Un sitio 3^δz+η tiene (δ,η)=(0,0),(−1,−c/3) o (1,c). Poner l=w+δ y P=3^(x+δ). Una inversión en el sitio de largo d y r impares, ganancia 3ʳ/2ᵈ, fija a lo sumo un resto de n módulo 3^max(0,r−l), dada la palabra del origen. En los lados c ya está fijado por la palabra. En el ensayo afín da visita si la ganancia supera P o si en empate las constantes dan un origen menor. La equivalencia en densidad para reloj libre se justifica en [Ventana](VENTANA.md).

Si se elige el menor d de una visita a un sitio, d>0 y el propio sitio no sirve, cada prefijo inverso propio tiene ganancia ≤P. La última letra inversa debe ser impar. Para el exceso v=r−l se tiene

    0≤v−α(d−j)≤p,      d=j+⌊λv⌋.                                      (2)

El segundo resultado usa p<α. Esto incluye empates. Por tanto, si hay solución de reloj permitido la mínima usa v≤Q. Recíprocamente una solución de v≤Q tiene d≤j+⌊λQ⌋ por el precio. La solución vacía cumple ambas condiciones. Se conserva el éxito de reloj relativo acotado al avanzar, por [Desfase, §2](DESFASE.md#2-dos-límites-de-reloj-diferentes). Basta la consulta final en t.

Considerar una **primera fecha** j de éxito, de reloj libre o con límite relativo. Se exigirá que Sᵢ≥0 hasta t, j≤t. Elegir un sitio con visitante de reloj permitido, pero sin visita con límite relativo más pequeño, y tomar en él el mínimo d. En nuestro uso v>0, x+δ≥0 y el sitio vacío no sirve. Cortar la inversión justo tras el impar l, o en el comienzo si l=0. La primera parte tiene longitud j+u con u≥0, pues su ganancia es P/2ᵘ≤P. Llega a un entero m′ que satisface

    m′=2ᵘn+b,        b entero,        |b|≤C(1+j)2ᵘ.                       (3)

En efecto, por la barrera q_U≤w/3. El desplazamiento de entrada en el recorrido de m′ hasta el sitio es ≤l 2ᵘ/3, ya que cada uno de sus impares aporta la ganancia del prefijo inverso anterior dividida por tres veces la ganancia final P/2ᵘ. El término de η cuesta a lo sumo 2·2ᵘ. La integridad se ve realizando la relación en cualquier entero grande de la clase.

Sea Nⱼ(u) el número de estas posibles primeras partes para la palabra del origen, con todas las restricciones siguientes y sin exigir la prolongación ni cifras ternarias adicionales. Exigir la barrera hasta j, las cotas de ganancias indicadas, la relación (3) y la ausencia de sincronización previa que se precisa ahora. En un lado el estado final de la comparación es (δ,η) distinto de (0,0), luego no se sincronizó antes. En el centro una sincronización anterior en i<j implica que el visitante completo llega al centro en i con d−j+i pasos. Esto daría un éxito anterior también con el límite relativo. Para el ensayo 3, si i<16<j, prolongar hasta 16. En j=16 se puede omitir esta restricción. Estas condiciones acerca de la primera parte se pueden comprobar sólo con los primeros j bits.

Para u fijo se tiene Nⱼ(u)≤C(1+j)2ᵘ. Dado b se conoce m′ módulo 2^(j+u) por (3), lo que fija la palabra. Para u≤ε j^(1/3) y j grande, la probabilidad inclinada de que Nⱼ(u)>0 es ≤C exp(−c j^(1/3)). En efecto, avanzar u pasos desde m′ y comparar desde allí con n las j letras de U. El nivel de partida es el número de impares de esos u pasos, entre cero y u, y el aditivo es entero de módulo ≤C(1+j)3ᵘ. El nivel final es δ≥−1. Aplica directamente el [lema uniforme de sincronización](RELOJ_SOCIO.md#2-sincronización-uniforme-para-una-lista-que-puede-crecer), tomando ε pequeño. En consecuencia, para cualquier potencia fija k≥0,

    ∑_{u≥0} (1+u)ᵏ pᵘ E_* Nⱼ(u) ≤ Cₖ exp(−cₖ j^(1/3)).                 (4)

Para los u grandes basta 2p<1. La afirmación cubre los j pequeños aumentando Cₖ. Se puede sumar sobre los tres sitios. Los primeros dieciséis bits se exigen al convertir a densidad, no al aplicar el lema de sincronización.

## 3. Cota superior por el resto de la inversión

En la diferencia del lado izquierdo de (1) elegir la primera fecha de éxito verdadero j≤t. Si el centro tiene visita elegirlo, y si sólo se tiene la pareja elegir un lado sin solución de presupuesto Q. El mínimo d en el sitio elegido exige v>Q. Después del corte (3) faltan v impares en h=⌊λv⌋−u pasos. Necesariamente h≥v. La ganancia acumulada por esta última parte, en logaritmo de base tres, queda ≤αu hasta la última letra impar y termina en αu+ξ, con ξ=v−α⌊λv⌋ en (0,p]. Si ξ>p no hay caso.

En una inversión legal pesa a lo sumo 9·3^(−v) la condición ternaria, incluidas las dos cifras ya fijadas. Contar las palabras finales en la ley inclinada. Hasta h−1 se tiene un puente de la marcha reflejada desde αu hasta p−ξ, sobre cero. Por [Renovación, (1)](RENOVACION.md#normalización) y h≥v su masa es ≤C(1+u)(1+v)^(−3/2). Al volver al conteo de las palabras y aplicar la condición ternaria, el factor es

    3^(−v) α^(−v) p^(−h+v) ≤ ρ^(λv) pᵘ,

por ρ^λ=β p^(−λ)/3. Por tanto (4) da una masa inclinada de los primeros j bits y las cifras ternarias de a lo sumo

    C exp(−c j^(1/3)) ρ^(λv) (1+v)^(−3/2).                           (5)

Se han olvidado las restricciones sobre los bits posteriores. Para éstos usar la barrera hasta t, necesaria porque una caída por precio se ve aun con presupuesto cero. Desde x≥0 la esperanza inclinada de β^(Sₜ) sobre la continuación alta es ≤C(1+x)(1+t−j)^(−3/2), sumando la cota del puente. Con 1+x≤1+j, multiplicar por 2¹⁶ρᵗ y sumar en j≤t y v>Q. La convolución en j es O((1+t)^(−3/2)) por (5). Queda la cota superior de (1).

## 4. Una distribución de residuos que permite forzar una visita larga

Para R grande tomar k=⌊λR⌋, de modo que ⌈αk⌉=R. Elegir una palabra W de k bits con R impares, todas sus alturas no negativas y desplazamiento de entrada q_W≤C₀, bajo la ley inclinada condicionada a esas tres propiedades. Por [Puentes, §2](PUENTES.md#2-cuántas-palabras-de-partida-hay) su masa antes de normalizar es ≍(1+k)^(−3/2) y hay ≍2ᵏ F(k) palabras equiprobables. Con W(x)=(3ᴿx+e_W)/2ᵏ definir el residuo aleatorio

    Z=e_W/2ᵏ mod 3ᴿ.

Tiene probabilidad puntual ≤C/(2ᵏ F(k)), pues e_W/3ᴿ=q_W≤C₀ y a peso y largo fijos cada entero e_W viene de una única palabra.

**Veto uniforme.** Si b es unidad ternaria, para cualquier desplazamiento a y A≥0,

    P(alguna inversión legal de a+bZ con ≤R impares y ganancia >2ᴬ)
        ≤ C(1+A)pᴬ.                                                    (6)

Sólo importa que el cambio a+bZ sea una biyección coherente en los restos módulo 3ˡ para l≤R. Las divisiones por potencias de dos se toman en dichos módulos.

En efecto, en el argumento de [Puentes, §3](PUENTES.md#3-veto-simultáneo-en-el-centro-y-en-la-derecha) el resto de una inversión infractora al llegar al impar l determina **un** resto de Z módulo 3ˡ, por invertibilidad de b. Detenerse al primer cruce de 2ᴬ. El largo d′ cumple λl−d′∈(A,A+λ−1] y la masa inclinada de las palabras infractoras de l impares es ≤C(1+A)(1+l)^(−3/2) por el puente reflejado hasta la penúltima letra. Separar en W el sufijo de sus últimos l impares, de largo h. Si el prefijo de largo i=k−h tiene altura binaria v=λ(R−l)−i, hay O(2ᵛ) sufijos por resto. En efecto su término entero está determinado módulo 3ˡ y su desplazamiento es ≤C₀2ᵛ. La razón de los pesos del sufijo y la infractora es p^(h−d′)≤C p^(A+v), pues λR−k queda acotado. El prefijo cuesta ≤C(1+v)(i+1)^(−3/2). Sumar primero en i≤λ(R−l) usando 2p<1 y luego en l. El coste es ≤C(1+A)pᴬ(1+k)^(−3/2) antes de dividir por la masa de las palabras W. Esta prueba vale con cualquier a,b sin pérdida dependiente de R.

## 5. Implantar la visita en 16 sin imponer bits futuros

Elegir un entero B≥2, grande pero fijo, y Q=B+R. Leer los bits del origen y sus primeras B cifras ternarias bajo la ley habitual. Para lo que sigue sólo se necesitan los primeros 16 bits, ya fijados por el padre. Llamar w₀ al peso en 16. En el centro y₀=T¹⁶n, unidad ternaria, invertir hasta el impar w₀+B. Las divisibilidades dependen sólo de las primeras B cifras ternarias de n. Siempre hay una elección con a lo sumo cuatro pasos por impar. Desde un valor y que es unidad, elegir 1≤h≤4 con 2ʰy≡1 mod 3 y, salvo en el último impar, 2ʰy≢1 mod 9. Los dos h de la paridad requerida difieren en dos y no pueden dar ambos 1 módulo nueve. El nuevo valor es (2ʰy−1)/3, tras h−1 pares y un impar inversos. En el último impar se usa sólo módulo tres. Fijar una elección determinista con esos datos.

Escribir n=n_B+3ᴮz en las coordenadas ternarias. Al terminar esta inversión el sitio es y′=a₀+2^(d₀−16)z, donde d₀ es el número de pasos empleados. Se cancelan exactamente w₀+B factores de tres. La pendiente es una unidad. Imponer y′≡Z mod 3ᴿ con la distribución de §4. Se ha hecho legal la inversión de W desde y′, con ganancia 3ᴿ/2ᵏ≥1. Elegir otras C_B cifras de z para que al terminar W el nuevo valor sea −1 módulo 3^C_B. Es posible porque vuelve a quedar una pendiente unidad en las cifras siguientes. Así se admiten C_B impares inversos consecutivos. Tomar C_B tan grande, en función sólo de B, que

    (3/16)^(w₀+B) (3/2)^C_B > 3^w₀/2¹⁶

para los seis pesos w₀ posibles. Entonces hay visita afín estricta al centro en 16. Completar las cifras restantes de forma uniforme. El cambio ternario es independiente de los bits posteriores al prefijo del padre. Toda realización de este modelo de residuos da el éxito en densidad, porque las condiciones de la visita indicada son finitas.

Respecto de la ley habitual, la densidad de probabilidad de la ley cambiada está acotada por

    C·3^(R+C_B)/(2ᵏ F(k)) ≤ C′_B/F(⌊λQ⌋),                             (7)

por la probabilidad puntual de Z. El corte B se mantiene fijo al final. Para que (7) produzca la cota inferior de (1) falta comprobar que, bajo la nueva ley, todavía sobreviven al ensayo Q al menos c F(t) de los orígenes.

## 6. Evitar todos los sustitutos de menor presupuesto

La ley cambiada conserva la medida de Jₑ,ᴮ>t porque esa condición usa sólo los bits y las primeras B cifras. Es al menos dₑ(a,t)≥c₀ F(t) por [Plazo](PLAZO.md). El mismo c₀>0 sirve para todos los padres. Ampliar la condición a t≥16 pequeños se justifica por monotonía. Vamos a probar, con una constante que **no depende de B,R ni t**, que en la ley cambiada

    P(Jₑ,ᴮ>t, Jₑ,ᵠ≤t) ≤ C ρ^(λB) F(t).                               (8)

Elegir la primera fecha j del ensayo Q, y un sitio que tiene visita permitida en Q pero no en B. Su solución de mínimo reloj tiene exceso v>B. Como antes hacer el corte (3), en el impar l=w+δ. Hacer un **segundo corte** al consumir B impares más. Sea j+h el largo total de la inversión hasta este punto. Por minimalidad la ganancia hasta allí es ≤P, luego

    A=h−λB≥0,           ganancia hasta el segundo corte = P·2^(−A).

Para cada palabra hasta ese punto se fija un resto de n módulo 3ᴮ. Su coste es ≤9·3^(−B) en la ley cambiada, pues ese tramo se dejó uniforme. En el segundo corte, el sitio es una función afín de z con pendiente 2ʰ. Esto se obtiene como en §5, también en los lados al usar l=w+δ. Condicionadas las primeras B cifras, el sitio es por tanto a+bZ módulo 3ᴿ, con b una unidad, para cada inversión elegida. Los términos a,b pueden depender del padre, los bits y las B cifras. La ley de W es la misma para todos ellos.

Faltan v−B impares, entre 1 y R. Para una visita deben dar una ganancia **estrictamente mayor** que 2ᴬ, porque en exceso v>0 no hay empate de precios por la independencia de las potencias. El veto (6) cubre **de una vez** todas las inversiones restantes. Por cada palabra de la parte entre ambos cortes la cota incluyendo el segundo corte es

    C·3^(−B) (1+A)pᴬ
        = C ρ^(λB) pᵘ (1+A) αᴮ p^(h−u−B).                           (9)

La última igualdad es la identidad de §3. El factor final αᴮ p^(h−u−B) es la masa inclinada de la segunda parte, leída hacia atrás. Sus letras no tienen que ser las de W.

Dada la primera parte y su u, al leer la segunda parte la distancia binaria al precio exigido empieza en u y cambia en +1 para par y 1−λ para impar. La media es cero. La distancia debe seguir no negativa hasta el impar B de esta parte, en el cual vale A. La distancia más uno, puesta a cero si se cruza por debajo del piso, es una supermartingala no negativa. El único salto hacia abajo tiene tamaño λ−1<1. Parar al impar B, primero con tope finito y luego por Fatou, da

    ∑ (1+A) αᴮ p^(h−u−B) ≤ 1+u,

sumando sobre todas las palabras permitidas y todos los h. Con (9) y (4) resulta para los primeros j bits y las cifras de la ley cambiada una cota inclinada C ρ^(λB) exp(−c j^(1/3)). En j<16 el prefijo de 16 bits se completa como el del padre para la regla de §5. La ley de las cifras cambiadas no requiere ningún bit después de ese prefijo. El argumento de (6) vale uniformemente con las constantes que resulten. Para pasar a la cota de las continuaciones se puede omitir la obligación de completar el prefijo y pagar el factor usual 2¹⁶. Se mantiene la barrera hasta t, pues Jₑ,ᴮ>t. El mismo puente final y la misma suma en j que en §3 prueban (8).

Escoger ahora B fijo con C ρ^(λB)<c₀/2. Para R suficientemente grande la nueva ley deja al menos c₀ F(t)/2 con visita verdadera al centro en 16 pero vivos en el ensayo Q hasta t. Volver a la ley de partida por (7) da el minorante de (1). Los Q menores se incluyen reduciendo la constante por monotonía del suceso de supervivencia en Q. Termina la prueba.

## 7. Consecuencias

* **Prolongar pocas cifras.** Existen un entero fijo H y una constante c>0 tales que para todos los padres y plazos del teorema, dₑ,ᵠ(a,t)−dₑ,ᵠ⁺ᴴ(a,t)≥c F(t)F(⌊λQ⌋). Basta hacer que la cota superior del resto a Q+H sea menor que la mitad del minorante a Q. Las mesetas de la criba tienen así longitud uniformemente acotada, sin obtener aquí un H numérico. La propia construcción da una visita en 16 de peso w₀+Q+C_B.
* **Factor inicial.** En [Perfil](PERFIL.md) reemplazar la condición inicial J₁>L por J₁,ᵠ>L al definir A_L. Su límite Aᵠ(a) existe por el mismo argumento armónico. En la prueba por [Separación](SEPARACION.md) un encuentro inicial con ese presupuesto se conserva hasta t. Los visitantes de peso acotado del ensayo terminal estricto cumplen el presupuesto a t grande. Para los falsos positivos sólo se consideran visitantes completos de reloj ≤t+⌊λQ⌋. Si se sincronizan antes en el centro en i, el reloj del visitante en i es ≤i+⌊λQ⌋. Por ello el descarte de sincronizaciones tempranas de aquella prueba sigue siendo válido. Todas las demás estimaciones son cotas superiores por olvido de restricciones. Al pegar extremos queda para Q fijo el mismo factor terminal Φₑ y el mismo factor de primeras fechas Ψₑ. En particular,

      lim_{t→∞} dₑ,ᵠ(a,t)/dₑ(a,t) = Aᵠ(a)/A(a),
      Aᵠ(a)−A(a) ≍ F(⌊λQ⌋).

  El cociente de densidades de primeras fechas a Q fijo tiene ese mismo límite. La segunda comparación es uniforme en Q por (1) y las cotas positivas del perfil.
* **Intervalos.** En [Desfase](DESFASE.md) los apartados 2–4 se aplican directamente con L=⌊λQ⌋ siempre que Q≤η f(t) para η pequeño. El apartado 5 sólo se requiere para el tiempo libre. Por diferencia y el mismo argumento en octavas, el número de n≤X del padre con Jₑ≤t<Jₑ,ᵠ es de orden X F(t) F(⌊λQ⌋)/589824 para t grande, log₂ X≥t−b f(t), Q≤η f(t), con b,η positivos suficientemente pequeños. Se toma η de modo que el error de las dos transferencias sea o(X F(t)F(⌊λQ⌋)). Se puede usar una misma constante exponencial para las cribas truncadas de esa gama después de fijar la del ensayo libre.

La cota (1) mide el error de recortar los visitantes cuando la consulta al origen tiene plazo t. Insertar una visita de reloj grande en un subconjunto de densidad positiva no da aún una fórmula que valga para cada n.
