# Cuántas divisiones hacen falta para una primera oportunidad

[Mapa de las 96 filas](MAPA_FAMILIAS.md) · [Código](divisiones_filas.py) · [Índices y relojes](evidencia_divisiones_filas.txt) · [Rachas largas](RACHAS_FILAS.md)

Para cada fila hemos encontrado el mínimo número de salidas pares que permite que **algún miembro** se reúna con un menor de su fila, contando desde el quinto sitio y sin que el menor use más salidas impares. La búsqueda admite rachas impares arbitrariamente largas y dos relojes independientes.

| Mínimo del mayor en salidas pares | Filas |
|---:|---:|
| 1 | 14 |
| 2 | 56 |
| 3 | 25 |
| 4 | 1, la 49 |

Cada testigo de la tabla da dos progresiones infinitas. Falta cubrir todos los índices positivos de una misma fila. El condicionamiento sobre los impares conserva esa meta. En efecto, si todos llegan al 1, se puede prolongar allí el reloj del mayor con vueltas 1→2→1 hasta igualar o superar el número de impares del menor. Recíprocamente, si cada índice positivo de una fila conecta con un índice menor, se aplica la [inducción del mapa](MAPA_FAMILIAS.md).

## Qué se cuenta

T(x)=x/2 si x es par y T(x)=(3x+1)/2 si x es impar. E y O designan respectivamente esos dos pasos. La división incluida en O no se cuenta como E. En Fᵣ(k)=r+96k, 1≤r≤96 y k≥0, el quinto sitio es

    P=p+qk,    p=T⁵(r),    q=3^(1+número de O desde r en cinco pasos).

Buscamos A=p+ql con 0≤l<k. Partimos de P y A, con palabras W y V que conducen al mismo sitio positivo. W tiene t letras O y e letras E. V tiene s letras O y f letras E. Pedimos s≤t. Los relojes posteriores al quinto sitio son i=t+e y j=s+f. La columna E de la tabla de evidencia equivale a f.

## Eliminar la cota de longitud

Sean a₀,…,aₑ₋₁ los números de O anteriores a cada E de W en orden. Para V se usan b₀,…,b_{f−1}. Con una suma vacía igual a cero, definir

    D(W) = Σ 2^h (2/3)^aₕ,     0 ≤ D(W) ≤ 2^e−1.
    Tⁱ(P)+1 = (3/2)^t · 2^(−e) · (P+1+D(W)).

La segunda identidad resulta por inducción. O multiplica el valor aumentado en uno por 3/2 y E primero le suma uno y luego lo divide por dos.

Mientras 2^e≤q, toda reunión exige f<e. Si f≥e, de la identidad sale

    A+1 ≥ 2^(f−e)(P+1−2^e)+1 ≥ P+2−2^e > P−q+1.

Esto contradice A≤P−q. Escribamos d=t−s, δ=d+e−f, L=3^d y M=2^δ. También L<M, pues en caso contrario A+1≥P+1−(2^f−1)>P−q+1. Así d<2(e−f) por 9>8. Para e=0 ya hay contradicción. En los niveles sucesivos comprobamos 2^e≤q en todas las filas que quedan por resolver.

La condición entera es ahora

    R = M(A+1)−L(P+1) = L D(W)−M D(V),
    R ≡ (M−L)(p+1) mod q.

En el código R inicial se llama A. Se puede decidir qué enteros R son posibles sin fijar t. En el nivel de h impares previos se han usado a y b letras E. Elegir a′ entre a y e y b′ entre b y f. Las nuevas E se sitúan en ese nivel. Avanzar un nivel exige

    Z = R−L(2^a′−2^a)+M(2^b′−2^b),     R′=3Z/2.

Se exige Z par. El resto tiene denominador potencia de dos por la recurrencia y potencia de tres por las sumas que faltan. Por tanto es entero. Acotar en cada estado

    −M(2^f−2^b) ≤ R ≤ L(2^e−2^a).

Se acepta al llegar a (e,f,0). Hay finitos estados. Una transición sin emitir E aumenta el valor absoluto del resto salvo en cero, donde se omite el bucle. En sentido inverso, partiendo del estado de aceptación, se requiere 3 divisor de R′ y se despeja R. Ambos procedimientos coinciden para los 39 pares (f,d) repartidos entre los cuatro niveles, incluidos los enteros que ninguna fila usa.

## De las palabras a dos progresiones

Para listas admitidas se toma t máximo entre la última posición de W y d más la última de V, con cero para la lista vacía. Completar con O hasta t y s=t−d. El patrón de W fija un solo k módulo 2^i. En efecto, sumar 2^h al índice conserva los primeros h pasos y cambia la siguiente paridad porque q y las potencias de tres son impares.

Al despejar A+1=(L(P+1)+R)/M, el denominador divide una potencia de dos. Al invertir formalmente V desde el sitio común entero sólo aparecen denominadores potencia de tres. Así A es entero y también lo son los sitios intermedios de la inversión, pues una fracción reducida con denominador potencia de tres no podría perderlo en los pasos inversos. Cada paso inverso entero tiene la paridad prescrita. La congruencia da A≡p módulo q. Al aumentar k en su progresión, L<M garantiza finalmente p≤A<P. Desde ese representante, para todo z≥0 sirven

    k+2^i z,     l+3^d·2^j z.

Los relojes completos son 5+i y 5+j. El control vuelve a recorrer las dos trayectorias desde los miembros originales para cuatro valores de z.

## La fila 27 se puede hacer a mano

Aquí p=71 y q=243. Para e≤2, al probar los ocho pares (f,d) en la congruencia y el intervalo inicial sólo sobrevive e=2, f=0, d=2, R=18. Entonces D(W)=2. Si a₀=0 haría falta (2/3)^a₁=1/2, imposible. Si a₀≥1 la suma alcanza 2 sólo con a₀=a₁=1. Como t≥2, la palabra empieza OEEO y lo demás son O comunes.

Por tanto la reunión existe con ese presupuesto **si y sólo si k≡2 módulo 16**. Tras OEEO el sitio es (9P+11)/16 y el índice menor es (9k−2)/16. El patrón se verifica para k=2 y se conserva al sumar 16. En los números originales

    T⁹(219+1536z) = T⁵(123+864z),    z≥0.

La prueba de esta equivalencia es escrita. El resto de los mínimos combina la reducción escrita con conteo exacto en enteros y fracciones. No se ha formalizado el autómata. Se reproduce con `python3 -B divisiones_filas.py 4` en este directorio.
