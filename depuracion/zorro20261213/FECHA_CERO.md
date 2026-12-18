# Ratón, Leonas, Cigarras y Vicuñas · El extremo de fecha cero

17 de diciembre de 2026 · C268, B259 y A258 · [Intervalo desde 1](INTERVALO_RED.md) · [Primer contraste en 509](RADIO_ENLACES.md#a246--comparación-exacta-de-un-enlace)

## C268 · Quién puede descender en el comienzo

Sea T positivo con T(x)=x/2 en pares y (3x+1)/2 en impares, incluso tras 1. Los lados son 9k+2 y 81k+20 de índices 0≤k<N. A plazo H se admiten todas las [bajadas P,D,R,V](LISTA_TERMINALES.md) desde las fechas 0…H. Estudiamos el lado derecho x=81p+20, de código w=2p+1, y el primer plazo de conexión a un elegido de código menor.

* Para p≡3 módulo 8 y p<N≤2p el lado x está **siempre aislado en fecha cero**. Esto explica el extremo inferior del [intervalo de primeras fechas](INTERVALO_RED.md).
* Para N=2^(h+1) y cada c≥0 entero fijo, en toda altura h suficientemente grande hay **al menos 2^(5h/24) índices p≡5 módulo 8** en 2^h≤p<N que comparten una hoja en fecha cero con un derecho elegido inferior y conservan el código propio mínimo w hasta ⌊29h/24⌋+c inclusive.

Por tanto, admitiendo ambas clases, para cada fecha d de 0 a ⌊h/700⌋ se tienen al menos 2^(h/5) índices por altura suficientemente grande con primer descenso en red en d y código propio mínimo intacto hasta ⌊6h/5⌋+c. Para d positivo se usa C267. La población de este enunciado es la unión de dos clases y no se atribuye el intervalo entero a cada clase por separado.

## B259 · La inversión y la prolongación de 509

### Aislamiento de la clase 3

Escribir F(z)=3^r(z+1)/2^r con r=ν₂(z+1). Si p≡3 módulo 8, x≡7 módulo 8. La rama R lleva a s=54p+13, que es 7 módulo 12 y 1 módulo 3. Cuando F(x)≡3 módulo 4 sólo se lee s. Cuando F(x)≡1 módulo 4 la vertical de s da t=27p+6. La vertical de x da un valor 3 módulo 4 y de color 3 cuya única bajada es R al mismo t. Éste es terminal pues t≡7 módulo 8, 3 divide t y F(t)=F(x)/3.

[FechaCero.arbol](FechaCero.lean) comprueba los posibles orígenes de ambas hojas mediante una inversión finita. En cada nodo el valor v se representa por v+1=(ap+b)/d. Se empieza en (54,14,1) o (27,7,1). Las inversas de P,V,R,D tienen las transformaciones siguientes.

| Inversa | Coeficientes nuevos |
|---|---|
| P | (2a,2b−d,d) |
| V | (2a,2b,d) |
| R | (3a,3b,2d) |
| D | (4a/3,(4b−2d)/3,d) |

Se permite V aunque no se haya comprobado el color. Se permite R salvo inmediatamente después de una inversa P, que deja un par. Para D se necesita v≡1 módulo 3, de donde b≡2d módulo 3 pues 9 divide a y 3 no divide d. Se comprueban esos invariantes antes de usar cada nodo. El corte a≥162d excluye todo origen admitido porque b≥d y N≤2p. Las inversas libres crecen. Si no se ha cortado y v es un origen, necesariamente v≡2 módulo 9, por tanto b≡3d módulo 9. El cálculo exhaustivo hasta profundidad siete incluye la comprobación de que todas las ramas se cortan a más tardar allí y de que el único posible origen es x. Su otra representación requeriría un índice 9p+2≥N.

### Un lector en la clase 5

Partir de a≥0 y poner

    p=509+1024a,   q=143+288a,   x=81p+20,   A=81q+20,
    s=54p+13,      t=2175+4374a, X=T^10 x=3263+6561a.

Exigir X+1=2^R u con R≥6 y 3^R u≡3 módulo 4. En particular 8 divide a. Las diez primeras paridades de x son 1010110000. Los dos códigos son elegidos y q<p. En fecha cero se dan las rutas

    x → s por R,      x → t por D,D,V,D,V,P,      A → t por V,D,V.

En el lado derecho los valores donde se usa V son 3 módulo 16 y 5 módulo 8 respectivamente. En A se empieza en 3 módulo 16 y la segunda vertical parte de 2t+1. Como 3(t+1)=2(X+1), F(t)=F(X)≡3 módulo 4 y esta última vertical está permitida. Se tiene t≡3 módulo 12 y s≡7 módulo 12. Ambos son terminales. El índice distinguido de t es 725+1458a, mayor que p y 5 módulo 9. Así su código supera w aunque t sea menor en tamaño que s.

Hasta el comienzo en X la única visita a 20 módulo 27 a partir de la fecha 2 está en 3 y corresponde a s. Se comprueba con las diez paridades desde x≡20 módulo 27, o con T³x=46406+93312a y ν₃(4T³x+1)=3. Desde X la racha de R impares y el par que sigue no aportan visitas. En efecto X≡23 módulo 27 y el primer impar llega a 8 módulo 27. Desde dos impares se permanece en 8 módulo 9 mientras dure la racha. En fecha R+12 se llega a

    Z=(3^(R+1)u−1)/4 ≡20 módulo 27,       ν₃(Z+1)=1.

La valoración ν₃(u)=1 muestra que la hoja asociada es t. Se han tratado así las dos excepciones pequeñas del inicio. El [reloj por visitas](PREFIJO_EXACTO.md) permitirá controlar todas las hojas del plazo largo al elegir la terminación.

### Repetir la selección con diez cifras menos

Tomar H=⌊29h/24⌋+c, C=H−h, b=⌈C/1000⌉, L=C+b, l=L−28, J=⌈171L/50⌉, k=J+l y R=h−12−k. El presupuesto de [B254](PLAZOS_CONJUNTOS.md#b254--filtrar-ventanas-también-en-la-terminación) usa ahora h−10 en lugar de h. El cociente (h−10)/l tiene el mismo límite 24/(5·1,001)>4,794.

La condición de franja equivale a 2^(h−10)≤a<2^(h−9). La condición de orden y color de X fija una clase módulo 2^(R+2) por imparidad de 6561. Quedan 2^k posibilidades y los valores Z tienen paso 3^(R+9), impar. Además X≥x/2^10, así que Z es al menos una constante por p·(3/2)^R. Desde el par T^R X se aplica [el cálculo para los primeros pasos del centro](RELOJ_SEIS_QUINTOS.md#6-la-palabra-variable-y-las-dos-rachas-añadidas). Las restantes ventanas y la terminación son las de B254. Todas las visitas posteriores a Z dan hojas mayores que s. El recuento da al menos una constante positiva por 2^l/(l+1), que supera 2^(5h/24) para h suficientemente grande.

[FechaCero](FechaCero.lean) verifica la enumeración finita de coeficientes, las identidades de los índices y de las dos rutas y el margen del presupuesto. [Axiomas](evidencia_lean_fecha_cero.txt). La correspondencia con todas las ramas legales, la protección de visitas y el recuento asintótico son argumentos escritos.

## A258 · Contrastes en ambos extremos

[Control](control_fecha_cero.py) · [Dos índices](origenes_fecha_cero_20261217.txt) · [Evidencia](evidencia_fecha_cero.txt)

Se invierten los lectores en la franja completa a fecha cero para los 16384 índices p≡3 módulo 8 menores que 131072. Hay 8192 de cada clase de hoja única y ningún vecino. También se verifica el caso a=0 de la otra familia.

Con h=48000 y c=5 se seleccionan dos índices con la racha añadida en los extremos j=0 y j=J. Ambos leen t en fecha cero junto al elegido inferior y conservan código mínimo propio w en 58005. El reloj de pares anota 2875 y 2903 posiciones. Por otro camino se recorre T hasta el cierre y se recuperan las hojas de cada visita mediante su valoración ternaria. Las mediciones comprueban testigos individuales.

```sh
set -eu
R=$(mktemp -d)
python3 -B control_fecha_cero.py --tope 131072 --altura 48000 --adicional 5 --semilla 268 --intentos 500 --origenes "$R/indices" > "$R/control"
cmp "$R/indices" origenes_fecha_cero_20261217.txt
cmp "$R/control" evidencia_fecha_cero.txt
```

Compilar FechaCero con Lean 4.32.2 según [la preparación aislada](CUATRO_INTERMEDIOS.md#reproducción).
