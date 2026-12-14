# Dos relojes tras las seis vueltas de −5

[Ventana con margen seis](ALCANCE_DOCE.md) · [Cota ternaria](COLA_TERNARIA_DOCE.md) · [Último representante](ULTIMO_REPRESENTANTE.md)

**Qué cambia al liberar las cifras en base tres.** Con el margen seis y R≥20, la fracción que recibe a un menor en todo el recorrido está entre el 52,69 % y el 58,43 %. En el tramo estrictamente posterior a la cima sigue valiendo el intervalo del 5 % al 6 %. Un mismo origen puede tener reuniones en ambos tramos.

## Familia y plazos

T(n)=n/2 si n es par y (3n+1)/2 si es impar. Sᵢ(n) cuenta entradas impares en los i primeros pasos, desde la de índice cero hasta la de índice i−1. Tomar enteros u≥0 y fijar

    x = 786427 + 8⁶u,       Z = 1594319,      Y = T¹⁸(x)+1 = Z + 9⁶u,
    a = v₂(Y),             q = Y/2ᵃ impar,   Q = 3ᵃq,   K = 8⁶/9⁶,
    x+1 = KY+4(K−1),       T^(18+a)(x) = Q−1.

Se comprueba la fórmula de Y con doce impares en las primeras dieciocho entradas y traslación por 2¹⁸. Después vienen a pasos impares. Llamamos cima al sitio de índice 18+a. En adelante

    R≥1,   B≥0,   a≥10R+4B+6,   D=a+B,   H=18+a+R.

Todos son enteros. Una visita es Tⁱ(x)=Tʲ(m) para 0<m<x, 0≤i≤H, 0≤j≤D. Los dos tiempos se miden en pasos de T. Para las proporciones se usa densidad natural relativa en u a **a, B, R fijos**, restringiendo u sólo por v₂(Y)=a salvo indicación explícita. Así u>0. Por el teorema chino del resto, Q es uniforme entre los impares módulo 2ᴿ, independiente de cualquier resto de u módulo una potencia fija de tres.

## El criterio binario

Sea E la existencia de d≥2 y 1≤r≤R con

    Sᵣ(Q/3ᵈ−1) = Sᵣ(Q−1)+d,       Tʳ(Q/3ᵈ−1) = Tʳ(Q−1),
    λ = 2^(−d) (3/2)^g < K,        g = max(0,r−d−B).

Basta d≤R. La primera condición obliga a d≤r−1 porque ambos argumentos empiezan pares. Para cada d se puede probar sólo en min(R,L_B(d)), donde L_B(d) es el último r con λ<K. Se tiene d+B≤L_B(d)<3d+B y L_B(d)=L₆(d)+B−6. Las dos igualdades persisten al avanzar juntos. Bajo el equilibrio de pesos, las traslaciones por múltiplos de 2ʳ en Q/3ᵈ se cancelan en el encuentro. Así se decide por los r bits de Q, tomando un levantamiento divisible por 3ᵈ. Sea θ(B,R) la probabilidad de E.

- Para cualquier u, E **da un menor** en la parte posterior a la cima.
- Si 3^max(0,B−13) divide u, E es también necesario para una visita con 18+a<i≤H. En particular se obtiene equivalencia **sin condición ternaria para B≤13**.
- Si 3^(a+B+6) divide u, la equivalencia vale para el rectángulo entero. Si se exige además j≤i+B−18, basta que 3^max(0,B−12) divida u. Una cota negativa en j deja ese sitio sin visitas admisibles.

Para construir el menor de E, sea A=a−d. Usar

    m = 2^(A−g) 3ᵍq−1,    j = A−g+r ≤ D,    i = 18+a+r.

Tras A−g pasos impares llega a Q/3ᵈ−1. Como d+g≤r, la separación positiva K−λ es al menos 1/(9⁶·2ʳ). Aquí r≥3 y Y≥2ᵃ, de modo que (K−λ)Y>4 y m+1=λY<x+1. También j≤i+B−18.

## Reducir las visitas restantes a un corte

### Si i=18+a+r con r≥1

Supóngase que llega un menor al sitio N=Tʳ(Q−1). Sean e las entradas pares en sus j pasos. Se tiene N+1>Q/2ʳ, m+1<Y/2 y Tʲ(m)+1≤(3/2)ʲ(m+1). De (3/2)²>2 resulta j≥a−2r. El aditivo de Tʲ en denominador 2ʲ es a lo sumo 3ʲ−2ʲ por inducción. Luego

    m ≥ (2/3)ʲ 3ᵉ [N+1−(3/2)ʲ] > (2/3)^(a+B) 3ᵉ Q / 2^(r+1).

En efecto 2ʳ(3/2)ʲ/Q ≤ 2^(r−a)(3/2)^B < 1/2. Para e≥r+B+1 la última cota superaría Y/2. Así e≤r+B.

Sea t=j−r, W=Tᵗ(m), d=Sᵣ(W)−Sᵣ(Q−1), A=a−d. Al igualar las expresiones afines de las dos últimas palabras de longitud r se obtiene W=3ᴬq+c, con c entero y |c|≤2·3ʳ. Se pueden invertir desde c los últimos n=min(t,A)≥a−3r pasos que llegan a W. La diferencia inicial 3ᴬq garantiza la divisibilidad en cada inversión impar, pues se pierde a lo sumo un factor tres por paso.

Si c≠−1, ninguna referencia inversa w puede ser −1 porque T(−1)=−1. La magnitud |w+1| se multiplica por 2/3 en la inversión impar y a lo sumo por tres en la duplicación. Con E₀≤e duplicaciones, la magnitud final sería un entero positivo acotado por

    3^(r+1+E₀) (2/3)^(n−E₀) < 1.

En efecto n−E₀≥6r+3B+6≥3(r+1+E₀). Por tanto W=3ᴬq−1. Si d≥2 y g>0, de t≤A−g se deduce m+1≥λY por crecimiento máximo. Esto obliga a λ<K. Si g=0 la desigualdad ya se cumple. Se obtiene E.

Queda d≤1. Si t≤A el mismo crecimiento daría m+1≥2^(−d)Y≥Y/2. Luego ℓ=t−A>0. Invertir los últimos A pasos desde W y en paralelo desde −1. Si v son las duplicaciones, la diferencia pasa de 3ᴬq a 2ᴬ3ᵛq. Con k=−d,

    T^ℓ(m) = 2ᵏ 3ᵛ Y − b,      k≥−1,      1≤ℓ≤B−r+d≤B−1.      (C)

Aquí −b es la referencia entera al terminar de invertir. Puede salir b=1 si v=0. Si v≥1 se tiene 2≤b≤2ᵛ, porque en magnitud las inversiones son w↦2w y w↦(2w+1)/3 cuando es entera. Tras la primera duplicación la magnitud nunca vuelve a uno.

### Si i≤18+a

Si i<18 prolongar ambos relojes en 18−i pasos. En otro caso dejarlos iguales. Sean i′,j′ los nuevos tiempos y h=i′−18. El sitio común más uno es 3ʰY/2ʰ. El crecimiento máximo impone j′>h. Invirtiendo h pasos como antes resulta (C) con

    k=0,    ℓ=j′−h=j−i+18≤D+18.

## Qué elimina el corte finito

Sea s=S_ℓ(m). Toda visita de tipo (C) exige **s>12+v+v₃(u)**. Para probarlo supongamos lo contrario. Entonces es entero

    a₀ = m − 2^(ℓ+k) 3^(12+v−s) u.

Si k≥0 se copian las ℓ paridades de m desde a₀. El sitio en ℓ es 2ᵏ3ᵛZ−b. Si k=−1 se copian ℓ−1 paridades. Sea δ la última entrada módulo dos del camino físico de m. El sitio desde a₀ en ℓ−1 es (3ᵛZ−2b−δ)/3^δ. En este último caso no se exige que la siguiente paridad sea δ. Los dos blancos son positivos y T conserva los enteros no positivos, por lo que a₀>0.

El aditivo no negativo de la palabra copiada da 3ˢa₀<2^(ℓ+k)3ᵛZ en ambos casos. Así a₀<(m−a₀)Z/(9⁶u), de donde a₀<mZ/Y<KZ<786431. Este cálculo incluye los primeros representantes.

El [censo por dos métodos](cortes_ampliados.py) sigue todos los a₀ de 1 a 786430 hasta 1. El ciclo 1,2 no toca los blancos. El máximo visto es 28495741760<2³⁶ y el tiempo máximo a 1 es 319. Un método genera blancos hasta 2³⁶ y otro comprueba intervalos sobre las rutas, incluyendo todos los b del intervalo permitido y ambos δ. [Sólo hay un acierto](evidencia_cortes_ampliados.txt), a₀=786427 en ℓ=18, s=12, k=v=0 y b=1. Da m=x, excluido. Esto prueba la desigualdad estricta usando un cálculo finito.

Para los sitios posteriores, s≤ℓ≤B−1 prueba el segundo punto del criterio. Para los previos se necesita j−i≥v₃(u)−5. Como ℓ≤D+18, o ℓ≤B si se añade el tope dependiente de i, resulta el tercer punto.

## Las visitas que llegan en el paso 18

Se certifican 716 clases disjuntas de u con un menor en i=18 y j≤35. La masa exacta de esas clases es

    P = 88936/177147 = 0,5020463231…

La más amplia es u=1+3t. Para todo t≥0 llegan a 2125759+1594323t tanto x en 18 pasos como 699047+2¹⁹t en 19. Se puede comprobar el encuentro incluso cuando la segunda subida es corta.

[La búsqueda](precoces_doce.py) invierte desde 1594318+9⁶u. Tras j pasos inversos con s impares conserva una clase u=u₀+3^max(0,s−12)t y un sitio m₀+2ʲ3^max(0,12−s)t. Una inversión impar exige sitio 2 módulo tres. Una vez agotados los doce factores de tres, eso fija una cifra ternaria nueva. Basta conservar reglas con s=12+d, d>0, m₀<x(u₀) y 2ʲ≤8⁶3ᵈ. Se descartan las subclases cubiertas. La poda de búsqueda no interviene en la validez de las reglas exhibidas.

El [árbol ternario](PrecocesDoce.lean) lee las cifras menos significativas primero. Una hoja a profundidad d ocupa 3^(11−d) restos entre los 3¹¹. Las tres ramas de un nodo son incompatibles y las hojas no tienen descendientes. [Lean](MargenVariable.lean) verifica los testigos por traslación para todo t≥0, el número de hojas y la suma recursiva de sus pesos. [Python](evidencia_precoces_doce.txt) comprueba además la disjunción resto a resto y los testigos por iteración. La fracción P mide una cobertura certificada, puede haber más clases.

## El resultado conjunto

Sea F la fracción sin visitante en todo el rectángulo. Existe porque a,B,R están fijos. Para cada palabra inversa desde cada sitio se imponen integridad, paridades y dos desigualdades afines en u. Son uniones finitas de clases con posibles extremos finitos. Para D≥35,

    0,441874254 (1−θ(B,R)) ≤ F ≤ (1−P)(1−θ(B,R)).

La derecha usa las 716 clases y la independencia entre u módulo 3¹¹ y Q módulo 2ᴿ. La izquierda, válida también para D<35, se prueba en la [cota ternaria](COLA_TERNARIA_DOCE.md). Para B=6, R≥20, la [ventana anterior](ALCANCE_DOCE.md) da 6555/131072≤θ≤0,0590231930 y se obtiene el intervalo anunciado redondeando hacia afuera. El [orden al crecer los plazos](ULTIMO_REPRESENTANTE.md) explica por qué F disminuye.

## Qué queda dentro de la base X

Los restos u≡0,1,2 módulo tres dan respectivamente x≡91,59,27 módulo 96. De ellos sólo 91 y 27 pertenecen a la [base mixta](TRES_UNOS.md#la-condición-sobre-el-tres-y-el-cambio-de-base). En el 59, el visitante de 19 pasos es precisamente (2x−1)/3 y ya alcanza al propio x en un paso. Es útil separar ese tercio antes de decidir dónde buscar.

Cada fila condiciona sólo por los restos indicados, además de fijar a. P es la masa de las hojas tempranas y L una cota inferior para la parte libre de cortes (C). Se promedian los [techos por resto módulo nueve](COLA_TERNARIA_DOCE.md#control-de-todos-los-cortes) en las cifras de u correspondientes. Así L(1−θ)≤F≤(1−P)(1−θ) para D≥35. La última columna da **1−F** con B=6, R≥20, a≥10R+30, redondeado hacia afuera.

| x módulo 96 | P | L | Cobertura en ambos tramos |
|---|---:|---:|---:|
| 59 | 1 | 0 | 100 % |
| 91 | 24322/59049 | 0,517449706 | 44,13 % a 51,31 % |
| 27 | 1855/19683 | 0,808173057 | 13,95 % a 23,96 % |
| 91 o 27 | 29887/118098 | 0,662811381 | 29,04 % a 37,64 % |
| Los tres | 88936/177147 | 0,441874254 | 52,69 % a 58,43 % |

Los intervalos del 91 y del 27 son disjuntos. Como el criterio posterior tiene la misma probabilidad en ambos, la diferencia proviene de los encuentros anteriores o de su solapamiento con los posteriores. La [cuenta exacta](evidencia_cola_ternaria_doce.txt) se incluye en el control ternario. Los resultados se refieren a esta familia de seis vueltas dentro de cada resto.

## Reproducción

Los cómputos se reproducen desde esta carpeta. Para Lean conservar dir y LEAN_PATH con los módulos Salidas, PuenteFases, Copa y TresUnos según [la base de tres unos](TRES_UNOS.md). La derivación de (C), el censo finito y los argumentos de densidad son escritos o computacionales. Lean cubre las reglas, la desigualdad de magnitudes y el encuentro por parejas.

```sh
python3 -B cortes_ampliados.py --tope 800
python3 -B precoces_doce.py --tope 35 --lean "$dir/PrecocesDoce.lean"
cmp "$dir/PrecocesDoce.lean" PrecocesDoce.lean
lean -o "$dir/AlcanceDoce.olean" AlcanceDoce.lean
lean -o "$dir/MargenVariable.olean" MargenVariable.lean
lean PrecocesDoce.lean
```
