# Ratón, Leonas, Cigarras y Vicuñas · El primer código a seis quintos de la altura

17 de diciembre de 2026 · C260, B251 y A250 · [Separación de intervalos](SEPARACION_CIERRE.md) · [Cola del código](COLA_CODIGO.md)

## C260 · Un exceso proporcional

Sea T el mapa positivo que divide al par por dos y lleva al impar a (3x+1)/2, prolongado tras 1. Un voto por cada índice derecho p con 2^h≤p<2^(h+1) y p≡3,5,7 módulo 8. Poner x=81p+20 y w=2p+1. Se toman todas las fechas desde cero hasta H=⌊6h/5⌋=h+C, con C=⌊h/5⌋, y desde cada una todas las bajadas gratuitas P,D,R,V. Contamos en B(h,C) los índices sin terminal de [código distinguido](INDUCCION_IMPARES.md) inferior a w en ese recorrido.

**Para toda altura h suficientemente grande, B(h,⌊h/5⌋)≥2^(h/5).** Todos los testigos construidos tienen p≡3 módulo 8. Se conserva la [cota superior](COLA_CODIGO.md#b248--la-cota-superior) O(2^(βh)/h^(3/2)) con β=H₂(log₃2). Los exponentes de las dos cotas son diferentes. El mismo argumento inferior tolera cualquier número fijo de fechas adicionales.

Este resultado descarta que el reloj uniforme de seis quintos asegure siempre una hoja de código inferior en el lado propio. **No se exige ser mínimo en la red.** Puede haber un [lector elegido inferior](RADIO_ENLACES.md), intermediarios o entradas por otros lados. Tampoco se excluye una hoja menor más tarde.

La prueba selecciona a la vez un comienzo de impares, una palabra de peso común y una terminación. Se permite que la terminación ocurra después de H. Así una sola prueba de separación da suficientes candidatos para alcanzar alguna de muchas terminaciones aceptables. El recuento de palabras se usa únicamente para elegir índices reales.

## B251 · Construcción de los índices

### 1. Parámetros y márgenes

Para admitir H=h+⌊h/5⌋+c con un c≥0 fijo usar en la construcción C=⌊h/5⌋+c. Elegir

    b=⌈C/1000⌉,     L=C+b,     l=L−28,     J=⌈7L/2⌉,
    k=J+l,          R=h−2−k,   D=2^L,       M=D·2^k.

Las letras L y D son locales a la prueba. L mide fechas, no el tamaño de la red. Al crecer h se tiene l→∞, R/l→5000/1001−9/2 y (R+J)/l→5000/1001−1. En particular, para h suficientemente grande,

    R≥0,49l,     R+J≥3,99l,     J≥3,5l.                                     (1)

Escribir θ=log₃2 y α=log_(3/2)2. Se usarán las cotas

    θ<0,631,    α<1,710,    3^(0,499l) / 2^l ≥ (3/2)^(−0,359l).              (2)

Bastan 3^631>2^1000, 3^171>2^271 y 3^858>2^1359, respectivamente. Todas las constantes en O(1) del argumento de tamaños son uniformes en la palabra, la posición y el índice elegido.

### 2. Comienzo de impares y visita excepcional

Fijar p en la única clase módulo 2^(R+2) que cumple

    x+1=2^R u,      3^R u≡3 módulo 4.

Existe por imparidad de 81 y de 3. Para R≥3 da p≡3 módulo 8. Se tiene ν₃(u)=1 pues x+1=3(27p+7). Los R primeros pasos son impares. Sea y=T^R x=3^R u−1. Sigue un paso par y luego uno impar. En la fecha R+2 se llega a

    Z=(3^(R+1)u−1)/4 ≡20 módulo 27,      ν₃(Z+1)=1.                           (3)

Aquí se usa que R es grande. Hasta R−1 las imágenes son −1 módulo 3 tras al menos un impar, y desde dos impares son −1 módulo 9. En la ventana de visitas interesan sólo las fechas a partir de 2. Hasta R son −1 módulo 9, y en R+1 el valor es 1 módulo 3. Ninguna es 20 módulo 27.

Para cada visita Y≡20 módulo 27 la hoja s asociada cumple

    e=ν₃(4Y+1)−1,      s+1=(4Y+1)(2/3)^e/3.                                (4)

Es la [identidad de fuente](COLA_CODIGO.md#la-cota-inferior-y-el-problema-de-las-hojas-gratuitas). En (3) da e=R+1 y s=54p+13, precisamente la hoja de código w. Basta que todas las demás hojas s>1 satisfagan s≥27w−14=54p+13 por [la marca](FECHA_ELEGIDA.md#antes-de-los-bloques).

En la franja hay exactamente 2^k índices de la clase elegida, que se escriben p=p₀+2^(R+2)a, 0≤a<2^k, empezando en el menor. Sus valores Z forman la progresión Z₀+da con d=3^(R+5), impar.

### 3. Muchas palabras protegidas del mismo peso

Para una palabra de longitud i y peso v escribir A para el término aditivo, de modo que

    2^i Tⁱ X = 3^v X + A,      0≤A≤3^v 2^(i−v)−2^i.                          (5)

Fijar m=⌊l/20⌋. Guardar palabras de longitud l que cumplan estas cuatro condiciones.

1. Empiezan en 0 y terminan en 1100, leyendo las paridades en orden cronológico con 1 para impar.
2. En todo prefijo de longitud i el peso v se aparta de i/2 a lo sumo l/1000.
3. El término A de la palabra completa es a lo sumo U=2^(L−4).
4. En ninguna ventana interna de m bits, de peso v y término aditivo A', se cumple 3^v divisor de 4A'+2^m.

Queda una fracción positiva absoluta para l grande. En efecto, con bits equiprobables la primera condición cuesta un factor 32. El fallo de la segunda tiene probabilidad o(1) por la desigualdad maximal de sumas centradas. También se obtiene sumando las cotas de cuarto momento O(i²/l⁴) sobre los prefijos. Por [el momento de la raíz cuadrada](SEPARACION_CIERRE.md#1-un-conjunto-de-términos-aditivos-con-peso-común), la tercera falla con probabilidad a lo sumo 12/4096, pues U=2^(l+24). En la segunda condición cada ventana de m bits tiene peso al menos m/2−2l/1000≥0,4m para l grande. Por (5) y la [inyección a peso fijo](VentanaTernaria.lean), la probabilidad de la divisibilidad con ese peso o uno mayor es a lo sumo 4(m+1)2^(−0,4m). La suma sobre todas las ventanas tiende a cero. Estas sustracciones no requieren independencia entre condiciones.

Por agrupación hay un peso W y al menos P≥c₀·2^l/(l+1) palabras guardadas de ese peso, con c₀ absoluto positivo. Sus términos A son distintos y W está entre 0,499l y 0,501l.

### 4. Cerrar más tarde y recuperar el mismo índice

Para 0≤j≤J tomar q_j inverso de d·3^(W+j) módulo M. Se elige j tal que

    ‖v·2^j q_j/M‖ > 2/D    para 1≤v≤U,                                       (6)

donde ‖·‖ es la distancia al entero más cercano. Se aplica [el argumento de separación](SEPARACION_CIERRE.md#2-una-separación-simultánea-en-el-círculo). En detalle, los puntos z_j=2^j q_j/M satisfacen 3z_(j+1)≡2z_j módulo uno. Si cada uno tiene una aproximación a_j/v_j con |v_j z_j−a_j|≤2/D, los errores E_j=M(v_j z_j−a_j) son enteros. El valor 3v_j E_(j+1)−2v_(j+1) E_j es múltiplo de M de tamaño ≤10UM/D<M. Por tanto es cero. Se deduce 3^J divisor de E₀ v_J. E₀≠0 por imparidad de q₀ y v₀<M. Esto exigiría 3^J≤2^(k+1)U. En realidad 3^J>2^(k+1)U por J≥7L/2, k=J+L−28 y 3^7>2^11.

Tras Z prescribir los k bits

    j unos,   la palabra guardada de longitud l,   J−j unos.                    (7)

El último tramo conserva el crecimiento. Cada palabra completa se realiza para un único a por la biyección de paridades en la progresión de paso impar. Denotar por X=T^h x el resultado. El peso total es W+J. El término aditivo de (7) varía con A en 2^j·3^(J−j) A más una constante fija. Así, para q inverso de d·3^(W+J) módulo M,

    qX/D ≡ constante + a/M + 2^j q_j A/M    (mod 1).

Como |Δa|<2^k, (6) implica que los P resultados son **distintos módulo D**. La elección de j es común a todas las palabras. Cada resultado conserva el índice que lo produce.

En el módulo D=2^(C+b) cada palabra de C+b paridades aparece una vez. En las últimas b posiciones probar bloques disjuntos de cuatro bits. El patrón 1101 significa que el valor de entrada es 11 módulo 16. Quedan a lo sumo D·(15/16)^⌊b/4⌋ residuos sin ese patrón en los bloques probados. Son o(P), ya que l=L−28 y b crece linealmente en C. Por tanto al menos P/2 índices, para h grande, tienen una fecha H' entre H y H+b−4 con T^H' x≡11 módulo 16.

En cada uno [el reloj λ](PLAZO_HOJAS.md) vale dos en esa fecha. Por [la ventana exacta](PREFIJO_EXACTO.md) todas las hojas mayores que 1 del plazo H se leen por visitas hasta H'+4≤h+L. La hoja 1 exigiría T^(H'+2)x igual a 1 o 5, imposible porque desde 11 módulo 16 los dos primeros pasos son impares y el valor inicial es al menos 11. Todavía falta proteger todas las visitas intermedias.

## Protección de las visitas

### 5. El cálculo desde el comienzo de una racha par

Para una palabra de i pasos con v impares, término A y valor de partida V se tiene la identidad

    2^i(4Tⁱ V+1) = 4·3^v(V+1) + E,       E=4A+2^i−4·3^v.                     (8)

Si V es par, la palabra comienza en cero para i≥1. Entonces E sólo puede anularse para i=2. Para verlo, aplicar las ramas de la palabra a −1 como funciones afines racionales. El primer paso da −1/2 y el segundo −1/4 con cualquiera de las ramas. En adelante el denominador reducido se duplica en cada paso. El valor final sería −1/4 exactamente cuando E=0. El caso i=0 se comprueba directamente.

Por (5) vale |E|≤4·3^v·2^(i−v). Si E≠0 y 3^(v+ν₃(V+1))>|E|, la valoración del lado izquierdo de (8) es la de E. En ese caso, para una visita relevante,

    e ≤ v+θ(i−v)+1.                                                           (9)

Al sustituir en (4) y usar TⁱV≥V·3^v/2^i se obtiene

    s+1 ≥ (8/9) V · (3/2)^(−(α+θ)(i−v)).                                     (10)

Para i=2 en (8), e=v+ν₃(V+1)−1, que puede ser mucho mayor. Si V+1=(3/2)^a(B+1) con ν₃(B+1)=1 se obtiene exactamente

    s+1 = (B+1)·2^v/3,                                                         (11)

pues 4T²V+1=3^v(V+1). Se usará este borde sólo cuando haya una visita a 20 módulo 27.

### 6. La palabra variable y las dos rachas añadidas

Poner V=T^j Z y X₀=T^l V. Así V es par por el primer bit guardado y V+1=(3/2)^j(Z+1). Desde Z, después de a impares consecutivos, ν₃(TᵃZ+1)=1+a. Para a≥1 resulta ν₃(4TᵃZ+1)=1 y no hay visita a 20 módulo 27. Por (3) el valor Z es al menos una constante positiva por p·(3/2)^R.

Durante los primeros i<m pasos desde V, si i≠2, usar (8) **desde y**, el valor par de la fecha R. El tramo tiene longitud 2+j+i y a lo sumo 1+i pares. El término E no se anula salvo en la propia fecha R+2 ya tratada. Se cumple la comparación de tamaños que da (9) porque ν₃(y+1)=R+1 y R≥0,49l. Por (10) el margen en el exponente sobre p es al menos R−2,341(1+m)−O(1), que crece linealmente. El mismo argumento sirve en i=2 desde V. Alternativamente (11) devuelve un múltiplo fijo de Z+1.

Para m≤i≤l, la cuarta condición sobre la palabra impide ν₃(4Tⁱ V+1)≥m. En efecto, reduciendo la fórmula de las últimas m posiciones módulo 3 elevado a su peso se obtendría la divisibilidad excluida. En todas esas fechas la segunda condición y (2) dan

    Tⁱ V ≥ V · 3^(i/2−l/1000)/2^i ≥ V · (3/2)^(−0,359l).

Por (4) queda un margen sobre p de al menos R+j−0,359l−m−O(1) en base 3/2. También crece linealmente.

La terminación 1100 asegura ν₃(X₀+1)=1. Si a es el valor anterior a esos cuatro bits, X₀+1=(9a+21)/16. Por tanto a partir de X₀ tampoco hay visitas después de uno o más impares sucesivos. Quedan las L fechas siguientes al plazo h. Escribir z=J−j para la longitud de la segunda racha añadida.

### 7. Si z≥0,64l

Prolongar los z impares desde X₀ cuantos más se pueda en esas L fechas. Si no hay un par, ya se han tratado todas. En otro caso se alcanza el par V' con V'+1=(3/2)^a(X₀+1) y a≥z. Para cada visita hasta L pasos después hay dos posibilidades.

* A los dos pasos, (11) da al menos (X₀+1)/3 para s+1. Ya se probó que X₀/p crece exponencialmente.
* A cualquier otra distancia i, el término E es no nulo. Se cumple 3^(a+1)>4·2^L para l grande, por 0,64>θ y L=l+28. Se aplica (10). El margen en el exponente sobre p es al menos

      R+J−0,359l−2,341L−O(1),

  positivo y de orden l por (1).

### 8. Si z<0,64l

En este caso R+j≥3,35l y j≥2,86l. Usar (8) desde V a través de **toda** la palabra variable, los z impares y un prefijo de a≤L pasos adicionales de peso v. Sean A el término guardado y A' el del último prefijo. El término combinado es

    A_total = 3^(z+v) A + 3^v(3^z−2^z) 2^l + 2^(l+z) A'.

Como A≤2^(l+24), A'≤3^v 2^(a−v) y 3^W≤2^l para l grande, existe una constante absoluta K₀ con

    0 < |E| ≤ K₀ · 3^(z+v) 2^(l+a−v).

La desigualdad estricta usa que V es par y el tramo supera dos pasos. Esta vez importa la cota especial sobre A. La mera cota de (5) para el tramo completo perdería parte del margen.

El primer sumando del lado derecho de (8) es divisible por 3^(W+z+v+j+1). Esta potencia supera la cota de |E| por j≥2,86l y a≤l+28. Así e≤z+v+θ(l+a−v)+O(1). Por (4) y las cotas de tamaño de V y X₀, el margen de logaritmo en base 3/2 de (s+1)/p es al menos

    R+j−0,359l−θl−(α+θ)(a−v)−O(1)
    ≥ (3,35−0,359−0,631−2,341)l−O(1)
    = 0,019l−O(1).

Esto completa la protección de las visitas, incluso en el tramo de menor margen. Todas las hojas distintas de la inicial superan finalmente 54p+13. Las constantes son uniformes en los testigos de la construcción y no se asigna una primera altura numérica a la conclusión.

### 9. Recuento

Cada una de las al menos P/2 terminaciones aceptadas corresponde a un p distinto. En consecuencia

    B(h,⌊h/5⌋) ≥ c₀·2^(L−28)/(2(l+1)) ≥ 2^(h/5)

para h suficientemente grande, ya que L=⌊h/5⌋+c+⌈C/1000⌉ y el margen lineal del exponente absorbe el denominador. Se obtiene la misma inferior si se incluyen las c fechas fijas adicionales.

## A250 · Verificación por dos recorridos

[Construcción](control_seis_quintos.py) · [Índices hexadecimales](origenes_seis_quintos_20261217.txt) · [Contraste independiente](contraste_seis_quintos.py) · [Evidencia](evidencia_seis_quintos.txt)

Se fijan h y c, y se prueban ambas posiciones extremas de la racha de J unos respecto al bloque variable. En cada candidato se pide primero la condición (6). Los índices guardados se escogen por terminación favorable y por tanto no son una muestra uniforme de población. Se comprueban las paridades ordinarias, la valoración de cada visita y la reducción por R a su hoja. Otro programa toma sólo los índices y los plazos. Reconstruye los terminales por el reloj de pares y comprueba el código mínimo sin usar las posiciones de las visitas.

| h | c | Plazo pedido | j=0, número de hojas anotadas | j=J, número de hojas anotadas |
|---:|---:|---:|---:|---:|
| 18000 | 0 | 21600 | 1046 | 1041 |
| 18000 | 5 | 21605 | 1058 | 1006 |
| 20000 | 0 | 24000 | 1164 | 1141 |
| 20000 | 5 | 24005 | 1145 | 1160 |
| 40000 | 0 | 48000 | 2299 | 2278 |
| 40000 | 5 | 48005 | 2303 | 2312 |

En los doce índices la hoja inicial da el mínimo propio. En el último, h=40000 y c=5 con j=J, el bloque 1101 sirve cuatro pasos después del plazo pedido. El mismo índice mantiene el código a 48000, 48005 y 48009. Las listas tienen 2311, 2312 y 2312 posiciones. El control guarda también los casos con j=0, donde se usa la segunda racha larga. Estos tamaños sirven para comprobar la construcción en casos individuales. La demostración asintótica no supone que las cotas de cardinalidad sean ya útiles en esas alturas.

[SeisQuintos](SeisQuintos.lean) verifica la no anulación para palabras que empiezan en cero con al menos tres bits, las identidades del comienzo, el resto de la terminación 1100, las desigualdades de potencias, la longitud de la separación y el margen aritmético bajo condiciones suficientes de tamaño. [Axiomas](evidencia_lean_seis_quintos.txt). La no anulación también se ve módulo ocho, pues A es par cuando el primer bit es cero y 3^v es impar. La selección de palabras, el recuento y la protección conjunta de las visitas se prueban por escrito.

```sh
set -eu
R=$(mktemp -d)
python3 -B control_seis_quintos.py --alturas 18000 20000 40000 --adicionales 0 5 --semilla 260 --intentos 200 --origenes "$R/indices" > "$R/control"
cmp "$R/indices" origenes_seis_quintos_20261217.txt
python3 -B contraste_seis_quintos.py --origenes "$R/indices" >> "$R/control"
cmp "$R/control" evidencia_seis_quintos.txt
```

Compilar SeisQuintos con Lean 4.32.2 según [la preparación aislada](CUATRO_INTERMEDIOS.md#reproducción). El segundo programa permite comprobar los índices guardados sin regenerarlos.
