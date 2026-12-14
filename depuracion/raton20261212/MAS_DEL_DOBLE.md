# Mersenne sin descenso hasta más del doble del índice

[Marcas nuevas](NUEVAS_MARCAS.md) · [Conteo de impares](ParesMarcas.lean) · [Cimas](DobleMarcas.lean) · [Trayectorias completas](SubidasMarcas.lean) · [Control](control_doble_marcas.py)

## Qué se excluye

Sea T(x)=x/2 en pares y (3x+1)/2 en impares. Se sigue iterando después de 1. Ponga M(e)=2^e−1, Z(e)=3^e−1 y U(b)=(9^b−1)/8. Desde M(e) se llega a la cima Z(e) en e pasos. Para e=2b−1 y 2b se llega a U(b) tres pasos después. El índice b empieza en uno. Dos relojes libres pueden tomar valores distintos, incluidos ambos extremos de sus intervalos.

**Para cada entero L≥4096 existe b con 3L/8≤b≤6L²+L tal que, poniendo m=2b+⌊L/4⌋, se cumple**

    T^t M(e) ≠ T^u M(f)
    para 1≤e≤2b−2,   f∈{2b−1,2b},   0≤t≤e+m,   0≤u≤f+m.

Se incluyen las dos subidas iniciales. Se excluye de la comparación el otro exponente del mismo bloque, pues sus cimas siempre coinciden en dos pasos. Hay infinitos b distintos y el margen posterior a cada cima es al menos 2b+⌊√b/11⌋, ya que b≤7L². En particular, un plazo de dos veces el índice después de las cimas deja infinitas obligaciones incluso si se dispone de todos los exponentes de bloques anteriores.

Si los relojes parten de U o de las cimas, la afirmación de ausencia hasta m ya vale para cada L≥29 con algún b en el mismo intervalo. Son barreras de tiempo. Siguen abiertas la posibilidad de encuentros posteriores y la llegada universal a 1.

La demostración combina Lean con una estimación diofántica escrita. [completo](SubidasMarcas.lean) recibe explícitamente las condiciones aritméticas Afuera y Apartar. Su verificación general queda fuera de Lean. Al final se incluye un segundo argumento elemental para la existencia de infinitos bloques.

## Dos centros que no pueden acumular tan pocos impares

Escriba sₜ(x) para la cantidad de entradas impares en los pasos 0,…,t−1. Para todo i≥0 y L≥1,

    máx(s_{12L²}(U(i)), s_{12L²}(U(i+L))) ≥ L.                 (1)

Sólo para esta cuenta se permite U(0)=0 con T(0)=0. Suponga que ambas cuentas son menores que L. Al dividir el plazo en 2L tramos de 6L pasos, alguno tiene sólo entradas pares en los dos caminos. Sea t su comienzo, x=U(i), y=U(i+L)=3^(2L)x+U(L), p=sₜ(x), q=sₜ(y), g=2L+q−p>0. Al final del tramo los sitios X,Y satisfacen

    3^p x ≤ 2^(t+6L) X < 3^p(x+2^t),
    3^q y ≤ 2^(t+6L) Y < 3^q(y+2^t).

Es la [cota afín](PodaMersenne.lean) a tiempo t seguida de divisiones exactas. Multiplique la primera fila por 3^g. Las dos cantidades centrales caen en el mismo intervalo semiabierto con extremo inferior 3^(q+2L)x y longitud 2^(t+6L). En efecto U(L)+2^t≤3^(2L)2^t y 3^(q+2L)≤3^(3L)≤2^(6L). Los múltiplos de 2^(t+6L) han de coincidir y Y=3^g X. Esto es imposible porque U(i+L) es unidad módulo tres y T conserva esa propiedad. [salto_par y abundantes](ParesMarcas.lean) prueban (1).

## Encontrar el índice sin descenso

Fije d=⌊L/4⌋ y m(j)=2j+d. Llame alta a la cuenta de j si s_{m(j)}(U(j))≥L. Por (1), aplicado a i=6L², hay una cuenta alta hasta 6L²+L. Tome la primera en b. Necesariamente L≤2b+d.

La marca de b a fecha m(b) es nueva entre todos los índices positivos anteriores. De lo contrario, para algún j<b se cumpliría

    s_{m(b)}(U(j)) = s_{m(b)}(U(b))+2(b−j).

Al quitar los últimos 2(b−j) pasos se restan a lo sumo esos mismos impares, de modo que j ya tendría cuenta alta. [primera_larga](DobleMarcas.lean) usa una variante equivalente para obtener un testigo, tomando la primera aparición de la marca de un índice alto y trasladando la desigualdad a su fecha propia.

## Del peso al sitio físico

Ponga m=m(b)≤15L². Si T^t U(i)=T^u U(b) con 0≤t,u≤m, considere los enteros

    X = 3^(2b+sᵤ(U(b))) 2^(m−u),    Y = 3^(2i+sₜ(U(i))) 2^(m−t).

Por [margen_marca](RelojesMarcas.lean), |X−Y|<9·3^m. Los últimos m−u pasos añaden a lo sumo m−u impares. Por eso X≥3^(2b) 2^L. Se usará la condición **Afuera** para X,Y de la forma 3^a 2^v con exponentes naturales y v≤15L² en ambos números,

    X≠Y  ⇒  |X−Y| / X ≥ 9·3^d / 2^L.

Así X=Y y la factorización obliga a t=u y a igualdad de pesos ajustados. Al avanzar juntos hasta m se repetiría la marca nueva. Tampoco hay encuentro de las cimas a esos plazos, ya que al avanzar tres pasos después de la igualdad se obtendría una cita de las U con los mismos relojes. [elegir_tiempos y mas_del_doble](DobleMarcas.lean).

## Incluir los prefijos de subida

En la subida de M(a), el sitio tras t≤a pasos más uno es 3^t 2^(a−t). Dos subidas de exponentes distintos no pueden coincidir. Si una subida con t<a coincide con el sitio de otra trayectoria v pasos después de la cima Z(c), al multiplicar el sitio más uno por 2^v se tiene

    X = 3^t 2^(a−t+v),    Y = 3^(c+sᵥ(Z(c))),    Y < X < Y+3^v.

Las cotas salen de [cotas](InicioTernario.lean). La potencia de dos positiva impide igualdad. Sea K=⌊L/8⌋. Para L≥40 en cualquiera de las dos orientaciones se tiene X≥2^K 3^v.

* Si la cima es la del exponente f del bloque b, la cuenta de impares de Z(f) hasta m+3 es al menos L. Luego c+sᵥ(Z(c))≥2b−1+L−(m+3−v)≥K+v.
* Si la subida es la de f, se tiene X≥2^(f+v). De 3^5≤2^8 y 5K+8v≤5(f+v), usando v≤2b+d y 2b≥L−d, sale la cota.

El exponente positivo de dos es a lo sumo 2m≤30L². Basta entonces **Apartar**, la condición

    X=3^a 2^q > Y=3^c,  1≤q≤30L²  ⇒  (X−Y)/X ≥ 2^(−K).

Así se excluye también el caso mixto. [separar_mixto y completo](SubidasMarcas.lean) combinan los tres casos sin suponer ninguna llegada.

## Separación relativa de potencias

Sean α=log₃ 2 y X,Y dos productos de potencias de dos y de tres con exponentes binarios entre 0 y H. Si X≠Y y esos exponentes coinciden, el error relativo |X−Y|/X es al menos 2/3. Si difieren en q≥1,

    |ln(X/Y)| = ln 3 · |qα−p|    para algún entero p.

Usamos [Jeffrey C. Lagarias, Ternary Expansions of Powers of 2, lema 2.2 (1), ecuación (2.4)](https://arxiv.org/pdf/math/0512006#page=11). Su desigualdad da |qα−p|≥1/(1200 q^13.3). Como ln 3>1 y 1−exp(−z)≥z/2 para 0≤z≤1, resulta en las dos orientaciones

    |X−Y|/X ≥ 1/(2400 H^14).                                    (2)

Para L≥4096, H=30L², se cumple 2^K≥2400 H^14. Basta verificar 2^512≥2400(30·4103²)^14 y avanzar de ocho en ocho, pues (513/512)^28<2. Esto prueba Apartar. También prueba Afuera ya que 9·3^d 2^K≤2^L. La conclusión sobre las subidas queda así justificada.

### Rango adicional para las cimas

Para Afuera basta H=15L². Desde L=1024 se tiene 2^⌊L/2⌋≥21600 H^14, comprobando las bases 1024 y 1025 y avanzando de dos en dos con la misma razón. Como 3^d≤2^(L/2), sirve (2).

El [control por enteros y fracciones](control_doble_marcas.py) cubre el intervalo restante.

* Para 37≤L≤90 use P/Q=79335/125743. Para 91≤L≤1023 use 10781274/17087915. En ambos casos Q>H, la fracción es irreducible y 2H|Qα−P|<1. El determinante |Qp−qP|≥1 implica |qα−p|>1/(2Q). Entonces el error relativo es al menos 1/(4Q). Se verifica 2^L≥36 Q 3^d. Para acotar ln x con x=2,3 se suman 30 términos de 2Σ z^(2k+1)/(2k+1) desde k=0 con z=(x−1)/(x+1). El resto es a lo sumo 2z^61/(61(1−z²)).
* Para 29≤L≤36 se recorren 1≤q≤15L². Basta comparar 2^q con las potencias de tres vecinas usando el mayor de ambos números como divisor, por monotonía a cada lado. Las razones con ambos exponentes a favor de un mismo número dan error al menos 1/2. En L=28 falla Afuera para 2^1054 y 3^665. Ese fallo concierne sólo a la desigualdad auxiliar.

### Una vía elemental para infinitos bloques

La existencia de infinitos bloques con prefijos completos también se obtiene sin la estimación externa (2). Para α irracional tome los denominadores Q que mejoran estrictamente la distancia al entero más cercano de Qα. Son ilimitados por el principio del palomar aplicado a las partes fraccionarias. Para el entero más próximo P se tiene mcd(P,Q)=1, pues un divisor común daría una distancia aún menor a un denominador menor. Para 1≤q<Q y p entero,

    1 ≤ |Qp−qP| ≤ Q|qα−p| + q|Qα−P| ≤ 2Q|qα−p|.

Tome L=⌊√((Q−1)/30)⌋. Entonces 30L²<Q≤30(L+1)². El error relativo es al menos 1/(4Q) y para Q grande 2^⌊L/8⌋≥4Q. Esto proporciona ambas condiciones en una sucesión ilimitada de escalas L. El lema externo permite cubrir **cada** L≥4096.

## Comprobación con enteros completos

Para L=4096 la primera cuenta alta está en b=3547 con 4111 impares al paso 8118. La mayor cuenta previa entre los candidatos con m≥L fue 4087. Se verificó directamente que los prefijos de M(7093) y M(7094) hasta las fechas 15211 y 15212, respectivamente, son disjuntos de todos los prefijos de M(e) hasta e+8118 para e=1,…,7092.

Para dos tramos deterministas finitos, cualquier intersección deja el último sitio de uno en el otro, avanzando juntos hasta agotar el plazo más corto restante. El control almacena los dos prefijos altos y coteja los extremos de todos los demás. El extremo común alto más uno tiene un factor primo ajeno a dos y tres, por lo que no aparece en las subidas anteriores. Para el resto se avanza en tramos de doce pasos por traslación exacta. La longitud binaria cambia a lo sumo una unidad por paso y se abre el tramo completo cuando el extremo buscado puede estar dentro. También se comparan todos los sitios de prefijos más cortos para 2≤b≤160, usando margen 2b+7.

[Salida reproducible](evidencia_doble_marcas.txt) · [Ejecución](comprobar_ocho.sh). Lean 4.32.2 certifica el recuento, la elección de una marca y las transferencias bajo las hipótesis aritméticas indicadas. Los límites de separación se justifican por escrito con la comprobación racional finita. La prueba de disjunción de los prefijos del ejemplo se contrastó en Python.

## El primer encuentro del ejemplo

Para f=7093 o 7094 el **primer sitio de su trayectoria que también visita algún Mersenne de exponente 1 a 7092 es 470**. El reloj del anterior se deja sin cota. Se llega a 470 sólo 82 pasos antes de la primera llegada a 1.

| Exponente f | Pasos desde la cima hasta 313 | Hasta 470 | Hasta 1 | Pasos desde M(f) hasta 470 |
|---|---:|---:|---:|---:|
| 7093 | 54348 | 54349 | 54431 | 61442 |
| 7094 | 54348 | 54349 | 54431 | 61443 |
| 23 | nunca | 194 | 276 | 217 |
| 24 | nunca | 194 | 276 | 218 |

Los exponentes 23 y 24 llegan desde 940, mientras que los mayores llegan desde 313. Ningún otro exponente positivo menor que 7093 visita 470. El mínimo margen común tras cada cima es 54349, contando también las dos subidas en la búsqueda.

La prueba de minimalidad requiere excluir un solo sitio. Si una trayectoria anterior tocara el camino de uno de los dos exponentes mayores antes de 470, por determinismo visitaría luego 313. [CitaTardia](CitaTardia.lean) comprueba los valores en los cuatro caminos, la primera llegada de los dos mayores y el paso de la exclusión de 313 a la cota mínima. Se amplía la pila de Lean para el cálculo directo de 54345 iteraciones desde U(3547). El núcleo comprueba esa igualdad sin axiomas.

El [control exacto](control_primera_cita.py) verifica la exclusión pendiente desde M(1) hasta M(7092). Como 313+1 y 470+1 tienen factores distintos de dos y tres, los dos sitios quedan fuera de las subidas y las cimas. Se revisan además los tres pasos hasta U y se siguen todos los centros hasta 1. El máximo observado fue 55466 pasos desde la cima en el bloque de índice 3546. El ciclo 1,2 excluye visitas posteriores. Para adelantar w pasos a la vez se usa la traslación exacta y se exige x>470·2^w. Como T(x)≥x/2 el tramo no puede ocultar una visita a los sitios buscados ni a 1. Las ejecuciones con w=12 y w=16 coincidieron. [Evidencia](evidencia_primera_cita.txt). Este mínimo es un resultado finito.
