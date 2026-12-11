# Vicuñas. Una rampa impar–impar–par que ningún vecino a distancia sublineal suele visitar

Fíjese t≥1, el atajo positivo T y la progresión de candidatos m≡−5 módulo 2ᵗ. Durante los primeros t pasos la palabra de paridades repite impar, impar, par. Todos esos sitios quedan en m o por encima de m. Si R(m)/m→0, la densidad relativa de candidatos para los que algún entero m−R(m)≤a<m llega a cualquiera de los sitios 0,…,t es **cero**. Se permite cualquier reloj del visitante y todo el intervalo de enteros a la vez. En cambio, para cada fracción fija 0<ρ<1 hay densidad positiva con un visitante ya en el propio m desde (1−ρ)m<a<m.

La exclusión a reloj y peso iguales es más fuerte. Para cada m de la progresión y cada 0≤j≤t, **el único entero positivo** con Tʲ(a)=Tʲ(m) y Sⱼ(a)=Sⱼ(m) es a=m. Aquí Sⱼ cuenta las salidas impares en j pasos. Estas afirmaciones también describen el comienzo de la trayectoria del cuarto vecino del [problema de las rampas de una división](EXCLUSION_DEL_TRIO.md).

## Las tres fases y todas sus preimágenes equilibradas

Sea c∈{5,7,10}, m≡−c módulo 2ᵗ y m>0. Las preimágenes de igual reloj y peso son exactamente las siguientes.

| Fase c | j≤t | Orígenes |
|---:|---:|---|
| 5 o 7 | cualquier j | m |
| 10 | 0≤j<5 | m |
| 10 | 5≤j≤t | m y m+1 |

Para trasladar una igualdad a la órbita con signo, reste m+c a los dos orígenes. Los primeros j bits se mantienen. En cada sitio el traslado es 3ˢ(m+c)/2ʲ, igual para ambos a peso equilibrado. En los modelos negativos, la magnitud sigue F(z)=z/2 en los pares y (3z−1)/2 en los impares, con ciclo 5→7→10→5. Un modelo inicial no negativo nunca alcanza un sitio negativo.

Sea z>c una magnitud que alcanzase el mismo sitio y peso que c a la misma fecha. Considere su primera entrada en el ciclo. La fase debe coincidir ya en esa entrada, pues el mapa permuta el ciclo, y también el peso ya que los sufijos son idénticos. Antes de entrar, todo impar del recorrido de z es al menos 7. El 1 queda en 1, el 3 va por 4 y 2 a 1, y el 5 ya pertenece al ciclo. En el ciclo de c todo impar es a lo sumo 7. Al multiplicar una trayectoria por 2 en cada paso, los pares no contribuyen factor adicional y cada salida impar de x aporta 3−1/x. En la primera trayectoria ese factor es ≥20/7 y en la segunda ≤20/7. A igual número de impares, la igualdad de sitios implica z≤c. Para los z≤c sólo se necesitan diez magnitudes. El 9 alcanza al 10 con igual peso en el paso 5 por 13,19,28,14,7. Las magnitudes 1,2,3,4,6,8 llegan a 1 y las otras fases del ciclo mantienen su desfase. Esto da la tabla.

En la fase c=5, los factores de pendiente en los primeros uno, dos y tres pasos son 3/2, 9/4 y 9/8. Cada bloque completo multiplica por 9/8. Las pendientes de todos los prefijos son ≥1 y el aditivo del mapa positivo es no negativo. La primera bajada de m por debajo de su inicio, si ocurre, es posterior a t.

## De la unicidad exacta a todos los vecinos cercanos y todos sus relojes

Basta contar visitas a y=Tᵗ(m). Toda visita a un sitio anterior continúa hasta ese mismo y. En la fase c, con s=Sₜ(m), se tiene y=(3ˢ/2ᵗ)(m+c)−Fᵗ(c), donde s difiere de 2t/3 en a lo sumo uno. En la progresión, la correspondencia m↦y es inyectiva.

Si Tⁱ(a)=Tᵗ(m), escriba d=m−a y h=max(i,t). A plazos fijos, 2ᵏTᵏ(x)=3^S x+B con 0≤B≤3ᵏ−2ᵏ. Si las pendientes difieren, el coeficiente de m al multiplicar por 2ʰ es un entero no nulo. El coeficiente de d y cada aditivo tienen módulo ≤3ʰ. Así m≤3ʰ(d+2). Si las pendientes coinciden, la factorización única fuerza i=t y pesos iguales, ya excluidos para todo a<m. Para R(m)=o(m), a t y plazo físico L fijos quedan por tanto descartadas las visitas desde ese intervalo con i≤L, para m suficientemente grande.

En la ventana [Y,CY), C>1 fijo, todos los inicios y destinos están en [1,U] con U=O_C((9/8)^(t/3)(Y+1)). Que una órbita salga de ese intervalo durante el recorrido está permitido. El [lema de imagen pequeña](../revision20261209/VISITAS_SIN_TOPE.md#cuántos-puntos-pueden-recibir-visitas-tardías) acota los sitios alcanzables con i≥L por O((L+1)(Uqᴸ+(3/2)ᴸ+1)), q=981/1000, si 2ᴸ≤U. Cada sitio cuenta a lo sumo un candidato en la progresión. Al dividir por sus (C−1)Y/2ᵗ+O(1) miembros, a t fijo queda Oₜ((L+1)qᴸ) al hacer crecer Y. Mandar L a infinito prueba el resultado también en densidad natural, sumando ventanas diádicas o aplicando el mismo argumento en [1,Y] y quitando un tramo inicial fijo.

**Plazo creciente.** Sea 1≤W=W(Y)≤Y, con W→∞. El resultado de densidad cero en [Y,CY) es uniforme en 1≤t≤(log₂ W)/64 para todos los visitantes a distancia 1≤d≤Y/W, en cualquiera de las tres fases. Tómese L=⌊(5/8)log₂ W⌋. En los relojes cortos, 3ᴸ(Y/W+2)=o(Y) por 3⁵<2⁸. En los relojes posteriores el error relativo es, con constante que sólo depende de C,

    O((L+1)·[3^(2t/3) qᴸ + 2ᵗ((3/2)ᴸ+1)/Y]).

El primer término tiende a cero porque 3^(2/3) q⁴⁰<1, equivalente a 9·981¹²⁰<1000¹²⁰. El segundo tiende a cero por 2ᵗ(3/2)ᴸ≤W^(1/64+5 log₂(3/2)/8). En particular se pueden tomar Y^(1−ε) vecinos y t de hasta (ε/64)log₂Y para cualquier 0<ε≤1 fijo. La ausencia de visitantes en la fase 5 se prolonga así hasta un tiempo creciente durante el cual tampoco hay descenso.

**Distancias proporcionales.** Dado 0<ρ<1, por la irracionalidad de log₂3 se pueden elegir s,i enteros con s≤i y 1−ρ<2ⁱ/3ˢ<1. La palabra de s impares y luego i−s pares hacia m comienza en

    a = (2ⁱm+2ˢ)/3ˢ − 1.

Es legal cuando 2^(i−s)m≡−1 módulo 3ˢ y entonces (1−ρ)m<a<m para m suficientemente grande. El teorema chino da la fracción 3^(−s) de cada progresión binaria, también en las ventanas anteriores para ρ fijo. Por ejemplo, s=53 e i=84 sirven para ρ=1/100. Mientras t permanece fijo, el límite superior de la fracción visitada por un vecino a distancia ≤ρm es Oₜ((1+log(1/ρ))ρ^(−ln(q)/ln(3))) cuando ρ baja a cero. Para verlo tómese L=⌊log₃(1/(2ρ))⌋ en la misma separación de relojes y hágase crecer Y antes de reducir ρ.

El [núcleo de Lean](VicunasFases.lean) certifica la desigualdad en el modelo con signo, los casos cortos y los márgenes enteros. El traslado a progresiones, la imagen pequeña y el límite tienen prueba escrita. El [cotejo independiente](cotejar_fases.py) enumera árboles inversos completos a reloj y peso fijados, tanto en enteros positivos como en los modelos con signo. [Salidas y axiomas](evidencia_fases.txt). Al prescribir cinco divisiones tras un número entero de bloques, la [primera cita aparece en la quinta](QUINTA_DIVISION.md).
