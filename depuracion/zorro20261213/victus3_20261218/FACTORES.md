# Ratón, Cigarras y Vicuñas · Acotar el efecto del padre sin fijar la fecha final

18 de diciembre de 2026 · [Perfil](PERFIL.md) · [Reloj del socio](RELOJ_SOCIO.md) · [Programa de intervalos](control/altura.cpp) · [Contraste](control/factores.py)

## 1. Dos cribas diferentes

Tomar positivos, T con par a la mitad e impar a (3n+1)/2, prolongado tras 1. La unidad en densidad es el parámetro de n=a+589824t para un padre fijo. Se usan las letras, las alturas Sⱼ=wⱼ−αj, las leyes y las funciones de [Perfil](PERFIL.md). La ley inclinada da a la entrada impar probabilidad α=log₃2 y a la par p=1−α. El parámetro ternario se mantiene uniforme e independiente. Usamos V⁻ y V⁺ de [Renovación](RENOVACION.md) y μ₋ de [Saltos](SALTOS.md).

Consideramos cribas que se aplican en **cada** fecha hasta el horizonte. El subíndice D se refiere al máximo de impares de cada visitante.

* La criba de [Precios](PRECIOS.md) compara desde 16 sólo el centro y exige una mejora estricta para eliminar. Basta conocer el peso y el sitio módulo 3ᴰ. Las tablas de esta nota usan esta criba con D≤3. Se denota por σ su primera eliminación.
* La criba Jₑ,ᴰ de [Reloj del socio](RELOJ_SOCIO.md) incluye la igualdad de precio cuando el aditivo da un menor. Admite tanto el ensayo central como el de tres sitios. Se usa σ=Jₑ,ᴰ cuando se quiere aproximar el verdadero ensayo. No se necesita la igualdad con D≤3 desde 16 porque el peso es ya mayor que 3 en los prefijos vivos. Para e=1 el inicio en 0 sí puede cambiar el resultado respecto del inicio en 16 cuando se limita al visitante.

En ambos casos la supervivencia exige Sⱼ≥0. Para las primeras 16 letras de los padres se verifica directamente. Un éxito por visitante recortado que no sea una caída exige Sⱼ≤Dp+1. En el caso central basta Dp. Esto se debe a que cada impar de la inversión suma p, cada par resta α y los lados desplazan en ±1. En la criba que admite empates, una igualdad en el sitio δ exige longitud j y peso wⱼ+δ del visitante. Esto sólo importa a tiempo acotado para D fijo en palabras por encima de cero.

## 2. El efecto inicial tiene un límite

Para cualquiera de las cribas, con qₐ=2¹⁶α^w p^(16−w), w=w₁₆(a), definir su factor inicial

    A_σ(a)= qₐ lim_{L→∞} E[1_{σ>L} V⁻(S_L) | prefijo del padre].

En las esperanzas de toda esta nota la ley es la inclinada. El límite existe por monotonía al aplicar la identidad armónica de V⁻. Dado que toda eliminación de la criba en la ley de residuos da una visita, y que el ensayo sin recorte de tres sitios termina dando visita al centro casi seguramente, se tiene A_σ(a)≥A(a)>0. Para el último punto se puede usar directamente la medida finita en caminos con masas en cilindros de largo L iguales a la probabilidad inclinada por el indicador de barrera cero y V⁻(S_L). Bajo esa medida, desde cualquier fecha fija una cola de letras impares tiene masa cero por el factor α elevado al largo y el crecimiento lineal de V⁻. Así vale el enlace de los lados por la primera salida de la racha impar, igual que en los enteros. En detalle, para la terna de resto 2 se avanza mientras el centro sea impar. Tras un par se obtiene una terna de resto 1. En esa terna una paridad decide cuál de los dos lados se une al centro. Se sigue al testigo elegido hasta el encuentro. Con probabilidad uno no queda un éxito bilateral sin visita posterior al centro. La otra inclusión es por conservación de la visita central.

Para la criba estricta, el límite mide el peso de no hallar nunca una pendiente mejor con D impares, con el factor armónico indicado. Para la que incluye empates,

    0 ≤ A_{Jₑ,ᴰ}(a)−A(a) ≤ C exp(−c D^(1/3)).                        (1)

En efecto, en la medida de caminos recién definida, la masa de la pérdida en una primera reunión en j con testigo necesario de peso r>D cuesta a lo sumo la cota (4) de [Reloj del socio](RELOJ_SOCIO.md#3-preparar-el-testigo) multiplicada por V⁻(x)≤C(2+r), pues x≤pr+1. Para j<16 se puede acotar prolongando hasta 16. Sumar en j,r. La igualdad de los límites de los ensayos completos se acaba de justificar en la misma medida.

## 3. El límite aparece en los cocientes de supervivencia

Sea d_σ(a,t) la densidad de σ>t en el padre. Para cada D fijo,

    d_σ(a,t)=c₀ F(t) [A_σ(a) Φ_σ(θₜ) + o(1)]                        (2)

con la normalización de [Perfil](PERFIL.md), c₀=(2παp)^(−1/2). La función Φ_σ es común a todos los padres y está acotada superiormente y separada de cero en las fases observadas para t grande. Por tanto d_σ(a,t)/d_σ(b,t)→ A_σ(a)/A_σ(b). No se mezclan presupuestos al comparar padres.

Damos los detalles adicionales de (2), que para una criba de presupuesto fijo no necesita el argumento de las inversiones largas. Reservar L letras al comienzo y L al final, t>2L. Para un peso final w con x=w−αt en [0,M], pedir la barrera cero en todas partes y σ>L al comienzo. Leer el extremo final desde la derecha con sumas Rᵢ. Imponer Rᵢ≤x y, a distancia i de la derecha, ensayar la criba en altura x−Rᵢ con precio estricto si las L−i letras anteriores del bloque ya contienen al menos D+1 impares. En ese caso determinan todos los sitios módulo 3ᴰ, incluido el izquierdo. Si faltan impares se omite la prueba local. En la zona t−L≤j≤t una igualdad es imposible en palabras sobre la barrera a t grande y L,D fijos, pues wⱼ≥αj. El evento del bloque se conserva al acortar el bloque si se pasó el largo.

Al ignorar las eliminaciones en L<j≤t−L/2 se pierde a lo sumo

    C_{M,D} ∑_{L<j≤t−L/2} (1+j)^(−3/2)(1+t−j)^(−3/2)
        ≤ C′_{M,D} (L+1)^(−1/2)(t+1)^(−3/2)

en probabilidad inclinada. Se usa la altura en [0,Dp+1] en una eliminación y dos veces (1) de Renovación. En la última mitad del bloque sólo se puede omitir un control si la primera mitad tiene ≤D impares, con probabilidad exponencialmente pequeña en L. El resto del camino que completa la altura x y la barrera cuesta a lo sumo C_M(1+L)(t−L+1)^(−3/2) por la misma cota.

Con los extremos así separados se aplica la fórmula local (2) de Renovación a la parte central. El primer factor límite es A_σ(a). El segundo B_σ(x) es el límite decreciente de las esperanzas del test del bloque de L por V⁺(x−R_L). Son continuas por la derecha y crecientes en x, porque el precio estricto permite la igualdad. La convergencia uniforme de los productos en x∈[0,M] se obtiene comparando dos longitudes a través de la misma densidad de peso w y aproximando x por fases accesibles desde la derecha, como en [Perfil, §3](PERFIL.md#3-pegar-las-dos-partes). Sumar en x=θₜ+k con factor βˣ da Φ_σ. La cola se acota usando sólo la barrera. Por [Plazo](PLAZO.md), aun el ensayo completo deja al menos una constante por F(t) de supervivientes, de donde la separación de cero. Esto prueba (2).

## 4. Dos barreras para acotar el límite sin prolongar el cálculo

Trabajar ahora con la criba estricta central. En un punto vivo de altura u≥0 y fecha j≥16, sea H el aporte futuro al límite condicionado en ese punto y multiplicado por μ₋, sin el prefactor qₐ. Siempre se tiene

    max(0,u−Dp) ≤ H ≤ u+α.                                            (3)

Para la cota superior basta quitar la criba conservando la barrera cero, usar la identidad armónica y μ₋V⁻(u)≤u+α por [Saltos, (2)](SALTOS.md#1-una-medida-para-leer-la-palabra-hacia-atrás). Para la inferior con u≥Dp exigir mantenerse sobre Dp en todos los pasos siguientes. Ningún precio del visitante supera 3^(Dp). Usar V⁻(y)≥V⁻(y−Dp) y la identidad armónica en esa barrera trasladada. Se obtiene μ₋V⁻(u−Dp)≥u−Dp. Por tanto se puede cortar el cálculo en cualquier horizonte o al superar un techo y encerrar **el límite infinito** entre los promedios de ambos extremos. En el inicio se multiplica por qₐ.

El [cálculo entero](control/altura.cpp) usa U=2⁵⁰, A=710363750770343 y A<αU<A+1. La desigualdad se verifica por fracciones para ln 2 y ln 3, sumando los primeros 72 términos de 2∑_{i≥0} z^(2i+1)/(2i+1) con z=(q−1)/(q+1). El resto es ≤2z^145/[145(1−z²)]. La altura se indexa por h=w−⌈αj⌉. Tras aplicar la criba se corta en el plazo o en h=techo, lo que ocurra primero. Con B=Uw−Aj los extremos enteros en unidades de U son

    max(0,B−j−D(U−A)),        B+A+1.

Para combinar par e impar se usan pesos inferiores (U−A−1,A)/U y piso en la cota inferior, y (U−A,A+1)/U y techo en la superior. Se comprueba que la banda entre jA/U y j(A+1)/U determina un único piso para cada fecha positiva. Los productos se hacen en 128 bits. En los plazos usados la altura en unidades reales es inferior a 1026 salvo los pequeños errores dirigidos. A lo sumo se multiplica por (1+1/U) por paso más 1/U por redondeo, lo que mantiene los valores almacenados por debajo de 1027U. El [segundo programa](control/factores.py) hace el recorrido en sentido contrario a plazo 160, agrupa por primera salida y promedia las multiplicidades enteras sin redondear en etapas intermedias. Cotéjanse los 162 estados iniciales, incluidos los ausentes en la lista de padres.

## 5. El piloto frente a 1695

Comparar 212383 y 1695, ambos de peso 11, con X módulo 27 igual a 11 y 22. Los intervalos se redondean hacia afuera. Para D=0 la igualdad de las dos cribas es exacta.

| D | Cociente de densidades a 160 | A 8192 | Intervalo para el límite |
|---:|---:|---:|---:|
| 0 | 1 | 1 | [1, 1] |
| 1 | 1,233964 | 1,226679 | [1,224553, 1,228516] |
| 2 | 1,233990 | 1,226679 | [1,223822, 1,229249] |
| 3 | 1,195972 | 1,190694 | [1,187248, 1,193937] |

Son cocientes de la criba central estricta desde 16. En D=3 la fracción superviviente a plazo muy largo del piloto queda entre 18,72 % y 19,40 % por encima de la del otro padre en el límite. Para el ensayo sin tope de visitantes se obtiene, por inclusión, μ₋A(212383)≤2,791726735. Dividir dos cotas superiores no daría una cota del cociente real.

[Intervalos a 160](evidencia/altura160.csv) · [65536](evidencia/altura65536.csv) · [1048576](evidencia/altura1048576.csv) · [Resultados y contrastes](evidencia/factores.txt). En D=3, 952 de las 1378 comparaciones entre los 53 estados de partida quedan dentro de los intervalos de límite a t=8192. Las demás recuerdan que (2) es asintótica. El modo `bash comprobar.sh altura` repite los tres cortes y el contraste.
