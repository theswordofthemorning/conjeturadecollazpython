# Cuánto se gana al alargar el reloj del origen

[Las dos primeras salidas](SALIDA_DOCE.md) · [Cálculo](alcance_doce.py) · [Cotas enteras](evidencia_alcance_doce.txt) · [Lean](AlcanceDoce.lean)

**Resultado.** En la familia de doce visitantes, dar al origen R pasos más tras la cima, con a≥10R+30 y presupuesto j≤a+6 desde el visitante, entrega un menor en una proporción θᵣ que sólo depende de R. Es creciente en sentido amplio y su límite θ cumple

    0,0500106811 ≤ θ ≤ 0,0590231930.

En particular, para todo R≥20 la proporción queda entre 5 % y 6 %. Incluso con R creciendo linealmente hasta (a−30)/10, más del 94 % de la familia condicionada sigue sin visitante menor **dentro de esos plazos**. Cambiar la longitud a cambia los orígenes. El resultado no afirma resistencia perpetua de un entero, ni se extrapola al conjunto de todos los positivos.

## Dominio y ley

Usamos el atajo T en enteros positivos y contamos Tⁱ(x)=Tʲ(m) con 0<m<x, i,j≥0. Sea R≥1 entero y fíjese a≥10R+30. Usar la [construcción anterior](SALIDA_DOCE.md#el-resultado-para-la-copa) con

    u ≥ 2²¹,   3^(a+12) | u,   x=786427+8⁶u,   Y=T¹⁸(x)+1=1594319+9⁶u=2ᵃq,
    q impar,   Q=3ᵃq,   K=(8/9)⁶,   x+1=KY+4(K−1).

Se toma densidad natural relativa en los u admisibles, con a y R fijos. Q se distribuye uniformemente en los impares módulo 2ᴿ, por la invertibilidad de 3 y el teorema chino del resto. El presupuesto principal total es i≤18+a+R. El [inventario de doce](SALIDA_DOCE.md#el-inventario-previo) excluye a todo menor hasta el paso 18+a inclusive. Se aplica también para a entre 40 y 109, pues el inventario sólo requiere los dos plazos indicados allí y las congruencias de la frontera. Se cuentan reuniones en los siguientes r pasos con 1≤r≤R.

## El criterio exacto

Para d≥2 sea L(d) el último entero r para el que

    λ(r,d) = 2^(−d) (3/2)^max(0,r−d−6) < K.

En particular d+6≤L(d)<3d+6, pues en 3d+6 se obtiene (9/8)ᵈ. Sₖ mide las entradas impares en k pasos. Para cada d con 2≤d≤R poner k=min(R,L(d)). Hay algún menor en la ventana si y sólo si para al menos un d se cumplen

    Tᵏ(Q/3ᵈ−1) = Tᵏ(Q−1),
    Sₖ(Q/3ᵈ−1) = Sₖ(Q−1)+d.

La prueba siguiente es la parte esencial. El visitante se permite libre, con dos relojes distintos. Las dos igualdades terminan siendo necesarias en unas coordenadas específicas porque el camino anterior fue largo y el reloj j limita las opciones.

### Por qué se fuerza la referencia −1

Supóngase una visita de un menor a N=Tʳ(Q−1) en j≤a+6 pasos. Sea e la cantidad de entradas pares del visitante. Como N+1>Q/2ʳ, m+1<Y/2 y Tʲ(m)+1≤(3/2)ʲ(m+1), tenemos j≥a−2r por (3/2)²>2. Además

    m ≥ (2/3)ʲ3ᵉ[N+1−(3/2)ʲ] > (2/3)^(a+6) 3ᵉ Q / 2^(r+1).

El primer paso usa el aditivo máximo 3ʲ−2ʲ en denominador 2ʲ. Para el segundo, 2ʳ(3/2)ʲ/Q≤2^(r−a)(3/2)⁶<1/2. Por tanto e≤r+6, ya que para e≥r+7 la cota superaría Y/2.

Cortar los últimos r pasos del visitante como [en ocho posiciones](SALIDA_DOCE.md#después-de-la-cima-toda-visita-corta-exige-copiar-una-racha). Poner t=j−r, W=Tᵗ(m), d=Sᵣ(W)−Sᵣ(Q−1), A=a−d. Se tiene W=3ᴬq+c con c entero y |c|≤2·3ʳ. Se pueden invertir n=min(t,A)≥a−3r pasos enteros desde c, con E≤e duplicaciones.

Si c≠−1 ninguna referencia inversa w puede ser −1, pues hacia delante −1 es fijo. En la coordenada |w+1| cada inversión impar multiplica por 2/3 y cada duplicación multiplica a lo sumo por tres, porque |2w+1|≤2|w+1|+1 y |w+1|≥1. La magnitud final sería un entero positivo acotado por

    3^(r+1+E) (2/3)^(n−E) < 1.

En efecto n−E≥6r+24≥3(r+1+E), y 3(2/3)³=8/9. Esto prueba c=−1. [Lean](AlcanceDoce.lean) certifica la desigualdad y el producto para cualquier sucesión de magnitudes con esas dos reglas. La obtención de la palabra inversa a partir de la reunión es escrita.

### El precio exacto de acortar la subida

Ya se tiene W=3ᴬq−1. Para d≤1 la [exclusión anterior](SALIDA_DOCE.md#agotar-todos-los-visitantes-a-cada-extremo) sigue íntegra. Sólo usa t−A≤6−r+d y, si d≠0, r≥2 porque ambas entradas son pares. Por tanto 2≤d≤r. Si r>d+6, entonces t≤a+6−r=A−(r−d−6). La cota Tᵗ(m)+1≤(3/2)ᵗ(m+1) obliga a m+1≥λ(r,d)Y. Como x+1<KY, es necesario λ<K. Si r≤d+6, λ=2^(−d)<K ya de partida. El encuentro en r con el peso correcto persiste hasta k al avanzar juntos, porque r≤k.

Recíprocamente, si el test se cumple en k, tomar g=max(0,k−d−6) y

    m = 2^(a−d−g) 3ᵍq−1.

En a−d−g impares llega exactamente a Q/3ᵈ−1. Su tiempo total es a−d−g+k≤a+6. El tamaño cumple m+1=λ(k,d)Y. La separación entre K y λ es al menos 1/(9⁶·2ᵏ), pues g+d≤k. Multiplicada por Y≥2ᵃ supera 4 y absorbe el término constante de x+1. Por tanto m<x. Esto prueba también que cada test en un paso previo válido da un encuentro en ese mismo paso. La menor posición de acierto es la primera reunión permitida con un menor.

## Por qué se pueden acotar todas las ventanas

Para d fijo el test a un paso k sólo depende de Q impar módulo 2ᵏ. La igualdad de pesos cancela las traslaciones. Al imponer más cifras, cada clase tiene dos extensiones equiprobables. Se puede trabajar en el espacio de bits independientes con el primero fijado a uno. En ese espacio el test a tiempo k implica el test a todo tiempo posterior. Por lo tanto θᵣ es la medida de una unión creciente y el límite es la probabilidad de la unión de los sucesos a tiempo L(d) para todos los d≥2. Esto usa continuidad de una medida de probabilidad en el espacio de bits. No se identifica una unión infinita de progresiones con su densidad natural sin controlar la cola.

### La parte calculada exactamente

Para cada d, el menor de los dos argumentos iniciales del test es X=Q/3ᵈ−1 y el mayor Z=3ᵈX+3ᵈ−1. X es uniforme en los pares módulo 2ᵏ. El [contador de fases](PRUEBA_POR_FASES.md#cuánto-cubre-el-test) usa estados (s,c) con Z=3ˢX+c e intercambia los argumentos si el nivel pasaría a negativo. Inicio (d,3ᵈ−1), éxito absorbente (0,0). Tras el primer paso par forzado, el bit de X en cada transición es justo, incluso tras invertir la orientación, porque las dos pendientes sobre el parámetro libre son impares. Para bit b poner b′=(b+c) mod 2 y s′=s+b′−b. El nuevo estado si s′≥0 es

    (s′,(3^(b′)c+b′−3^(s′)b)/2).

Si s′=−1 se obtiene (1,(1−3c)/2). Se puede descartar cualquier nivel que exceda los pasos restantes. Éste es el recuento exacto para d≤10.

Para d de 2 a 6 también se levantan directamente los dos caminos físicos, sin intercambiar su orden. En cada primer acierto se vuelve al resto de Q y se elimina toda subclase ya cubierta. Resultan 139 clases disjuntas de masa **6555/131072**. Para R≥20 están todas disponibles. Las masas de d=7 a 10 se suman como cota superior, permitiendo solapamiento.

### Una cota modular para d de 11 a 43

Se conservan el nivel s y el resto de c módulo M=1024. Sea B₀(s,c)=1 si s=0 y c≡0 mod M, y cero en otro caso. Para n pasos libres buscamos una cota superior del número de palabras que aciertan. Si F(s,c,b) es la transición anterior, usar

    Bₙ₊₁(s,c) = max sobre u=0,1 de la suma para b=0,1 de Bₙ(F(s,c+uM,b)).

El resto se reduce módulo M tras la transición. Conocer c módulo 2M determina ambos sucesores módulo M porque sólo se divide por dos. El bit omitido de c es el mismo para las dos ramas, de ahí el máximo exterior. La inducción prueba la cota aun permitiendo distintas extensiones en estados posteriores. Si s>n no es posible llegar a cero en n pasos. Después del paso inicial forzado se evalúa B con L(d)−1 pasos libres y se divide por 2^(L(d)−1). Para control, ocultar otra cifra nunca mejoró la cota y los cuatro valores de d=7 a 10 dominaron los recuentos exactos.

### El resto infinito

Antes de alcanzar nivel cero, toda discordancia de paridades sube o baja el nivel con probabilidades iguales. La presencia de discordancia se conoce antes de leer el bit. Se pueden suministrar los signos mediante una caminata simple independiente, consumiendo un signo sólo al discrepar. El éxito obliga a alcanzar distancia d en la dirección favorable en no más de n=L(d)−1 signos. Por reflexión, la probabilidad de este evento es

    Pr(Sₙ=d) + 2 Pr(Sₙ>d),

donde aquí Sₙ es la **suma de n signos justos**, distinta del contador de impares del criterio. La fórmula empareja por reflexión en la primera visita a d los caminos que acaban por debajo con los que acaban por encima. La suma binomial se usa de d=44 a 139.

Desde d=140, la cota es a lo sumo 2 Pr(Sₙ≥d)≤2(2/3)ᵈ(13/12)ⁿ, tomando el momento de (3/2)^Sₙ. Como n<3d+6 se suma una serie geométrica de razón (2/3)(13/12)³<1.

| Parte | Contribución al techo, redondeada hacia arriba |
|---|---:|
| Unión exacta de 2 a 6 | 0,0500106812 |
| Suma de 7 a 10 | 0,0004299190 |
| Módulo 1024 de 11 a 43 | 0,0082547412 |
| Reflexión de 44 a 139 | 0,0003278498 |
| Geométrica desde 140 | 0,0000000019 |

Se suma antes de redondear. La [evidencia](evidencia_alcance_doce.txt) también compara la primera posición con retrocesos físicos independientes en 896 ejemplos y contrasta los residuos completos de R=8 a 15 por dos métodos.

## Alcance

La convergencia en densidad uno del [test por fases](PRUEBA_POR_FASES.md) permitía crecer al reloj del visitante junto con la comparación. Aquí la cota j≤a+6 impone el plazo L(d) para cada diferencia de pesos. El [margen variable](MARGEN_VARIABLE.md) trata las ramas con d≤1, suprime la condición ternaria para la parte posterior con B≤13 y separa las clases de la base X.

Desde esta carpeta se reproducen los cálculos con Python estándar y Lean 4.32.2.

```sh
python3 -B alcance_doce.py --bits 10 --contraste 15
lean AlcanceDoce.lean
```

La reducción a las firmas y las cotas de probabilidad combinan prueba escrita y cómputos exactos. Sólo se formalizó la estimación de las magnitudes.
