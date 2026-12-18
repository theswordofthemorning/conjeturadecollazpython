# Ratón, Leonas, Cigarras y Vicuñas · Lectores de la segunda hoja

17 de diciembre de 2026 · C264, B255 y A254 · [Aislamiento](AISLAMIENTO_QUINTO.md) · [Ventana](VENTANA_EXACTA.md)

## C264 · Dos visitas que deciden todas las entradas

T divide al par por dos y lleva al impar a (3x+1)/2 en positivos, incluso tras 1. La red contiene ambos lados 9k+2 y 81k+20 de cada índice 0≤k<N. En cada fecha desde cero se permiten todas las [bajadas](LISTA_TERMINALES.md) P,D,R,V. Con p<N≤2p se estudia el lado derecho

    x=81p+20,     xᵢ=Tⁱx,     R=ν₂(x+1),     y=x_R,     t=y/2,
    B=ν₂(t+1),    E=R+B−1,     s=54p+13.

Suponer B≥2, R≥24B+103 y F(t)≡3 módulo 4, con F(a)=3^r(a+1)/2^r para r=ν₂(a+1). En particular y+1=2(t+1)−1≡3 módulo 4 y F(x)=y+1. El plazo puede crecer con R y B.

**Hasta E, x lee exactamente s y t. La primera lectura de t ocurre en R−1.** Para todo origen A de la red, fijar V=4B+5. El lado A lee t hasta E si y sólo si cumple alguna de estas visitas ordinarias. La última columna da su primera fecha de lectura.

| Encuentro | Fecha ordinaria | Primera lectura de t |
|---|---:|---:|
| TⁱA=x_V | i≤V+B | i+R−V−1 |
| TⁱA=2x_(V+1)+1 | i≤V+B+1 | i+R−V−2 |

En particular, **todo lector de t ya lee s a más tardar en 5B+6**. Así añadir t no trae vecinos nuevos al lado de p si se conservan todas las lecturas de s hasta E. La primera fecha de una entrada por s puede ser mucho menor que la fecha por t. La prueba no presupone que el lector sea elegido.

### Familias disjuntas en el reloj de un quinto

En la franja 2^h≤p<N=2^(h+1), fijar h≥100000 y E=⌊h/5⌋. Para **cada** entero 2≤B≤⌊(E−102)/25⌋ hay al menos 2^(3h/100) índices elegidos p≡3 módulo 8 aislados hasta E con dos hojas y segunda fecha E−B. Las familias son disjuntas por esa fecha.

En efecto, poner R=E+1−B, que cumple R≥24B+103. Escribir x+1=2^R u. Fijar u por

    3^R u ≡ 2^(B+1)·3^(1−B) − 1   módulo 2^(B+3).

El exponente negativo denota inversión modular. La clase da el orden B exacto y el color pedido para t. Impone una sola clase de p módulo 2^(R+B+3)=2^(E+4). Añadir 3^Q divisor de p con Q=⌊(17E+30)/7⌋+1. [La exclusión de otros lectores de s](AISLAMIENTO_QUINTO.md#b253--el-obstáculo-entre-10-y-11) usa esta última condición y p<N≤2p. El comienzo binario de aquella prueba sólo intervenía para asegurar que s era la única hoja propia. Aquí la tabla excluye a todo lector adicional de t. El período y el margen de conteo son exactamente los de C262. Se puede sumar también aquella familia de una sola hoja.

## B255 · Por qué bastan dos visitas

### Las lecturas propias

Hasta R−2 cada xᵢ es 3 módulo 4, con F invariante y sólo la bajada R de la lista, que vuelve al anterior o a s. En R−1 aparece también la bajada D a t. En R la bajada P devuelve t y la inversa impar devuelve x_(R−1). La hoja t es 1 módulo 3 y 3 módulo 4, de color 3, luego terminal. Desde R+1 hasta E se ven t y sus primeros B−2 pasos impares, que sólo permiten deshacer esos pasos o parar.

Para 0≤a≤R−1, la primera lectura de t desde xₐ se da tras R−a−1 pasos. Desde 2xₐ+1 ocurre en la misma fecha. En efecto, la vertical baja a xₐ y el paso ordinario avanza a 2x_(a+1)+1 mientras xₐ es impar. Antes de la fecha indicada no hay otra salida útil. La inversa impar vuelve a 2x_(a−1)+1, usando x_(−1)=s en a=0. El valor 2s+1 es múltiplo de tres y sólo permite la vertical a s. Esto prueba la suficiencia de ambas filas. Las fechas previas al encuentro de la tabla tampoco pueden leer t, por la cota de tamaño que sigue.

### Pasar al reloj físico

Sea j≤E la primera lectura de t por A y n el número de bajadas hasta t. Escribir ρ=3/2. Usamos A+1≤2(x+1), T(z)+1≤ρ(z+1) y t−1≥(y+1)/3=ρ^R(x+1)/3. Cualquier fecha que lea t debe ser al menos R−5 pues ρ^5>6. Además

    (4/3)^n (t−1) ≤ TʲA−1 < 2ρ^(R+B−1)(x+1),     7n<10(B+4).

La última desigualdad usa (4/3)^10>ρ^7. Sea Y=T^(B+2)t. La [regla de transmisión de las previas](VENTANA_EXACTA.md#de-las-ramas-a-la-ventana) da T^I A=Y con I≤j+B+2+2n. En efecto cada bajada invertida suma a lo sumo dos fechas a la visita desde el hijo. En la racha que parte de t se dan B pasos impares, uno par y uno impar. Así

    Y+1 ≥ (3/8) ρ^(R+B)(x+1).

Si hubo e pasos pares en esas I posiciones desde A, entonces Y+1≤2ρ^(I−e)(x+1). Por tanto

    R+B−5+e ≤ I < R+5B+13,       e≤4B+17.                                    (1)

### Una segunda evaluación en −1

La trayectoria de y a Y tiene D=B+3 pasos, de paridades 0, B unos, 0, 1. Evaluar esas mismas funciones afines en −1 y llamar Y* al resultado. Se tiene

    2^D(Y*+1)=3^(B+1)+3·2^(B+1),
    Y−Y*=3^(B+1)(y+1)/2^D.

Invertir ahora desde Y y desde Y* los mismos k pasos finales que dio A para llegar a Y. Denotar por aₖ la segunda evaluación. Para D≤k≤K=min(I,R+B+2), **aₖ es entero**. La diferencia entre las dos evaluaciones se multiplica por 2 o 2/3 en cada inversión y 3^(R+B+2) divide al numerador inicial porque ν₃(x+1)=1. Esto cancela todo denominador en la diferencia. No se exige que la palabra sea una trayectoria legal desde −1.

Poner U=16B+76 y k₀=D+R−U. Por (1) se tiene D≤k₀≤K y K−k₀≥4e. Probamos que a_(k₀)=−1.

* Se tiene |a_D+1|≤2^D|Y*+1|+2^D−1≤3^(B+3) por las fórmulas inversas. Desde D, si aₖ≠−1, ya no puede volver a −1. Al invertir una rama impar el valor absoluto de aₖ+1 se multiplica por 2/3. Al invertir una par se multiplica a lo sumo por 3, pues es un entero de módulo al menos uno.
* Si a_D≠−1, se tendría 1≤|a_K+1|≤3^(B+3)ρ^(−(K−D))(9/2)^e<1. En efecto 3<ρ³, 9/2<ρ⁴ y 3(B+3)+4e<K−D por (1) y la cota de R.
* Si desde −1 se sale por primera vez antes de k₀ o en k₀, el nuevo módulo es 1. Quedan al menos 4e pasos. La misma estimación con valor inicial 1 da una contradicción cuando e>0. Con e=0 no se puede salir.

Por ello las inversiones desde D hasta k₀ son impares y a_D=−1.

### Recuperar las dos palabras posibles

Leer en sentido directo la palabra de D pasos que lleva −1 a Y*. El denominador reducido de Y* es 2^D. La primera rama debe ser par porque la impar dejaría −1 fijo. Tras i pasos escribir qᵢ=2ⁱ(zᵢ+1) para el valor proyectado zᵢ. La rama impar triplica qᵢ y la par le suma 2ⁱ. Se tiene q₁=1 y q₂=3 con cualquiera de las dos ramas. Para i≥2 vale qᵢ≤3^(i−1). A partir de ahí la igualdad al paso siguiente exige igualdad y rama impar, pues 2ⁱ<2·3^(i−1).

En el último paso la rama par requeriría q_(B+2)=3^(B+1)+2^(B+1), mayor que el máximo. La rama impar da q_(B+2)=3^B+2^(B+1), que no es múltiplo de tres. El paso anterior fue par y q_(B+1)=3^B es máximo. Por tanto la única libertad de la palabra está en el segundo bit.

Si ese bit es impar la trayectoria real parte de y para llegar a Y. Si es par se pierde un factor tres de la pendiente y la partida real es 3(y+1)−1. Esto se deduce comparando los dos valores con la misma partida proyectada −1. Al retroceder otros R−U pasos impares se obtiene, a fecha i=I−k₀ desde A,

    TⁱA=x_U    o bien    TⁱA=3(x_U+1)−1=2x_(U+1)+1.                         (2)

Por (1) se tiene i≤U+4B+10<R−5. La primera lectura j es posterior. Por las lecturas propias descritas arriba, j es i+R−U−1 o i+R−U−2 respectivamente. En particular i≤U+B o i≤U+B+1.

### Acortar la búsqueda

Entre A y el punto (2) quedan a lo sumo B+1 pasos pares. En efecto en el primer caso ρ^U≤2ρ^(i−e') para el número e' de pares de ese tramo, de modo que i−e'≥U−1. En el segundo 2ρ^(U+1)≤2ρ^(i−e'), luego i−e'≥U+1. En particular I≥R+B+2 y K=R+B+2.

Desde k₀ hasta K sólo se invierten pasos de ese tramo. Poner k₁=D+R−V. Una salida de −1 hasta k₁ inclusive dejaría K−k₁=V−1=4(B+1) pasos o más, suficientes para repetir la contradicción desde módulo 1. Así a_(k₁)=−1. Se obtiene (2) con V y la fecha I−k₁ en lugar de U e i. La misma cuenta de la fecha j da la tabla y el plazo de lectura de s.

[SegundaHoja](SegundaHoja.lean) verifica los dos bits finales, el máximo del numerador, el paso inverso entero, las desigualdades de las dos reservas y el período. [Axiomas](evidencia_lean_segunda_hoja.txt). La inversión sincronizada, las estimaciones por productos, la lectura de ambas hojas y la equivalencia se prueban por escrito.

## A254 · Invertir la hoja y contrastar con las dos visitas

[Control](control_segunda_hoja.py) · [Evidencia](evidencia_segunda_hoja.txt)

Se invierten todas las bajadas libres desde t y luego hasta E pasos ordinarios. En cada nivel se descartan valores que, por el crecimiento máximo de T, ya exceden todos los orígenes posibles con el tiempo restante. Por separado se invierten sólo pasos ordinarios desde los dos valores de la tabla con sus plazos. Se comparan los diccionarios de códigos y primeras fechas. Para cada lector adicional hallado se comprueba también la última fecha sin t y la primera con t mediante el reloj de pares.

Para B=2,3,4,5,7,10,14 se fija R=24B+103. En cada clase se toman el primer y último índice de la franja con altura igual a la longitud binaria del período más tres.

* En 14 controles con la clase de aislamiento, ningún otro lado lee t. El último par tiene altura 2208.
* Entre 14 índices de entrada con p≡12 módulo 27, diez tienen otros lectores de t. Hay doce incidencias, todas de código inferior. En B=2 y 3 el visitante temprano de s aún no llega a t.
* En R=439 y B=14 se usa el primer índice de la clase p≡4341 módulo 19683. Hay exactamente un lector adicional de t y su código es superior. Entra a fecha 452 por la segunda fila y no cumple la primera. El contraste invierte 77536 estados ordinarios contando por separado los niveles.
* Para R=4,8,16,32,64 y B=4 se ensaya fuera de la garantía, usando posición 1 en lugar de V. La coincidencia en esos cinco bordes no justifica acortar la tabla general.

Las columnas de la evidencia dan clase, R, B, posición usada, indicador del extremo superior, altura, estados invertidos desde los padres libres, lectores adicionales, cuántos tienen código superior, cuántos cumplen la primera fila, cuántos requieren la segunda y primera fecha de otro lector, con −1 para ausencia.

```sh
python3 -B control_segunda_hoja.py --bloques 2 3 4 5 7 10 14 --bordes 4 8 16 32 64
```

Compilar SegundaHoja con Lean 4.32.2 según [la preparación aislada](CUATRO_INTERMEDIOS.md#reproducción).
