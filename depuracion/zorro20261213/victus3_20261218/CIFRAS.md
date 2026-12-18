# Ratón y Cigarras · Elección del piloto para cualquier reloj del paso 16

18 de diciembre de 2026 · [Diez padres](../DIEZ_PADRES.md) · [El paso 30](CRUCE30.md) · [Reloj del socio](EXCESO.md)

## 1. Qué se compara

Los diez padres del ensayo se fijaron con los datos de 14 cifras. En cada uno n=a+589824t, t entero no negativo. T divide al par por dos y aplica (3n+1)/2 al impar, siguiendo tras 1. Medimos densidad natural en t. En j=16 el centro y=T¹⁶n=Y+3¹³t tiene resto 2 módulo 3 y su lado izquierdo (y−2)/3 ya está entre 1 y n−1. Basta una visita al centro o al derecho 3y+2, por cualquier m entre 1 y n−1, con Tᵈm igual al sitio. Se limita d por el mismo K para todos los padres.

Sea sₐ(q) la proporción pendiente en este ensayo para K=16+f(q), f(q)=⌊log₂(3^(q+2))⌋. Sólo aquí q designa cifras de **t**, equivalentes a Q=q+2 de n. Ahora se une el filtro binario original de j=30, incluidos los casos de visita a un solo lado que el centro acaba eligiendo. En el [perfil binario](../evidencia_diez_padres.txt) de 2¹⁴ ramas se asigna peso 2 si no hay visitante, 1 si hay un solo lado, cero en los demás casos. La suma wₐ es 2796 en 212383, 3005 en 325567 y 3006 en los otros ocho. Por [el reparto por mitades](../DIEZ_PADRES.md) y coprimalidad la fracción pendiente conjunta es

    Rₐ(q) = wₐ sₐ(q) / 32768.

En la cola binaria infinita basta truncar y tomar límite. Designamos por A el piloto 212383. El cálculo con cotas demostradas abajo da

    Rₐ(q) − R_A(q) > 37/1000000

para los otros nueve y todo q≥0, también para el límite. En los primeros 25 presupuestos el margen supera 387/1000000. Los plazos K intermedios dejan el mismo ensayo en densidad, pues sólo hay éxitos nuevos en 16+f(q). Plazos más cortos que 16+f(0) dan la misma cuenta que q=0. Para interpretar el límite como visita con d arbitrario se usa [Ventana, §3](VENTANA.md#3-cuánto-cuesta-no-ver-una-visita-larga), en el paso 16 fijo. Un mero intercambio entre límite y densidad sería insuficiente. Nada aquí compara los 6790 padres restantes ni permite cambiar simultáneamente la regla del paso 30.

La prueba del margen es escrita con aritmética entera y racional reproducible. La parte Lean abarca [214 progresiones](evidencia/testigos24.csv). Son avances parciales dentro de las familias. El retiro de un padre requiere que **todos** sus parámetros tengan un certificado suficiente.

## 2. Primer cruce y conteo hasta 24 cifras

En el centro y el derecho se inicia la inversión con x=Y y e=13 o x=3Y+2 y e=14. Tras d inversiones la forma es x+2ᵈ3ᵉt mientras e≥0. El paso inverso par P duplica x. El impar I requiere x≡2 mod 3 mientras e>0, lleva x a (2x−1)/3 y rebaja e en uno. La última I que agota e deja una raíz

    d=16+l,   U=x+2^(16+l)t=(2ˡn+c)/9,   c=9x−2ˡa,   l≥4.

Antes de la raíz se controla 2ᵈ3ᵉ>589824 o igualdad con x≥a. El programa comprueba todos los nodos con d+e≤34. Fuera de ese triángulo 2ᵈ3ᵉ≥2^(d+e)>589824 y d+e nunca decrece. Así no se perdió una visita de densidad positiva en ese tramo.

Pasada la raíz, q inversiones I más, intercaladas con P, imponen un único t módulo 3^q y llevan la pendiente del candidato **por unidad de t** a 2^(16+l)/3^q, con l actualizado por cada inversión. El primer cruce de pendiente estricta 2ˡ<3^(q+2) sólo puede ser en I, con l=f(q) y f(q)=f(q−1)+2. Para q≤24 se comprueba además m<n desde el primer representante. Basta, en cada sitio inicial x₀+3^e₀t, la desigualdad 2^(16+f(q)) x₀ < a·3^(e₀+q), pues invertir sólo resta correcciones. Para q mayor el cruce de pendientes basta en densidad a plazo fijo. No se descartan casos físicos aislados de pendiente desfavorable en una afirmación universal.

En el primer programa, si en módulo suficiente se expresa el candidato como 2^(16+l)(t−u)/3^q, la siguiente I con reloj 16+l′ añade 3^q·2^(−16−l′) a u. Se comparten las continuaciones por l inicial y se trasladan las congruencias según la raíz. Se truncan cuando l−q>f(24)−24=17. Se separan las primeras nueve cifras para hacer uniones por períodos cortos. El segundo programa propaga enteros en el árbol de cifras, eligiendo la cifra que permite cada I. Los recuentos coinciden en las 250 filas y los 4782969 pesos del piloto, un peso por cada resto de t módulo 3¹⁴. Los pesos cuentan los hijos de 24 cifras aún sin visita.

* [Suma de inversos](control/exceso.cpp) · [Propagación física](control/digito.cpp) · [Tabla exacta](evidencia/exceso24.csv) · [Huella de los pesos](evidencia/pesos24.sha256).
* En el piloto aparecen 991372 centros y ningún derecho adicional entre 4782969 a q=14. A q=16 hay un primer derecho adicional, t=2184218. A q=24 hay 61266698248 centros, 489886 derechos adicionales y 221162348347 pendientes entre 282429536481.
* [Lean](lean/Exceso.lean) comprueba la forma de cada testigo en el [archivo generado](control/fichas_exceso.py) mediante `decide +kernel`. Para la fila (a,q,s,t,n,m,j,v), todas las parejas n+589824·3^q h, m+2ʲh, h≥0, mantienen la visita al sitio s. Si s=1, [Quince menos](../QuinceMenos.lean) usa los dos lados para dar un menor con cola común. [Axiomas](evidencia/axiomas_exceso.txt) de Lean 4.32.2. El núcleo certifica las identidades y el retiro de esas progresiones. La minimalidad y la exhaustividad del censo se comprueban por los dos programas.

## 3. Cota de lo que falta por ver

Una raíz a nivel l con q=0 lleva potencial 81/4ˡ. Después de q cifras, el potencial **ya multiplicado por la probabilidad de la palabra** es 81·3^q/4ˡ. Los hijos P e I se reparten ese potencial en razones 1/4 y 3/4, y al cruce designado cubre al menos 3^(−q). Truncar el árbol y después tomar límite da una cota aun con solapamientos. Antes de llegar a la raíz, dado x y e>0, las distancias a la I siguiente son 1,3,5,… o 2,4,6,… o no existe ninguna. La suma de 4^(−distancia) es a lo sumo 4/15. Por tanto un nodo de frontera d+e=34 paga por todas sus raíces a lo sumo

    81 (16/15)^e / 4^18.

Después de la raíz se carga el potencial restante en l−q=18 si aún no se llega a B=6 cifras. Hasta B se suprimen de una vez **todos** los caminos de cada resto ya cubierto. Al llegar a B se conserva la multiplicidad de los demás por l. Desde cada l se cuentan palabras por número de pasos e impares hasta el primer cruce, cargando 3^(−q) por palabra de q cifras totales. A los 480 pasos adicionales se carga el potencial de los supervivientes. [Programa](control/cola_exceso.py), [tabla con fracciones](evidencia/cola24.csv) y [resumen](evidencia/cola24.txt). El pago posterior a 24 acota sₐ(24)−sₐ(∞). En A resulta s_A(∞)>0,77491, en los otros nueve sₐ(24)<0,73431. Por sí solo el corte 16 favorece a los otros nueve.

## 4. Ahorro en los últimos 16 dígitos

Para acotar sólo los cruces que pueden ser el **primer éxito del parámetro**, en 22≤q≤130 cortamos p=16 dígitos antes de q. Hasta q−p basta contar prefijos vivos. Si hay Nᵢ(l) tras la I que consume la cifra i, al consumir la siguiente se obtiene

    Nᵢ₊₁(l) = 1[l>f(i+1)] ∑_{v<l} Nᵢ(v).

La inicialización es la lista tras B. En el corte, sólo cuentan l entre f(q−p)+1 y f(q)−p. Para un prefijo concreto el valor intermedio U recorre uniformemente los restos módulo 3ᵖ al variar las p cifras siguientes, porque el coeficiente es potencia de dos. Una continuación con impares en posiciones d₁<…<dⱼ desde el corte exige

    U ≡ ∑ᵢ₌₁ʲ 3^(i−1) 2^(−dᵢ)   (mod 3ʲ).

Se para al primer j con dⱼ+l≤f(q−p+j). Para j=p se unen los restos resultantes y se eliminan los que ya tienen éxito por **alguna** continuación con j<p. Todo éxito anterior satisface dⱼ+p−j≤f(q)−l, pues f crece al menos en uno. Esta última poda es por tanto válida también para listar los éxitos que vetan. El número restante por prefijo, multiplicado por N y dividido por 3^q, es una cota superior aunque pudieran coincidir residuos de prefijos distintos. La suma bruta sin restar ni unir reproduce los cruces de §3. Después de q=130 se vuelve a la cota de §3.

[Comparación](control/comparar.py) y [contraste físico independiente](control/sufijos.cpp) concuerdan en las [616 filas](evidencia/sufijos16.csv). En el piloto la cota inferior para s_A(∞) mejora a 0,7775582. Aun con reloj libre en 16 la fracción pendiente unida al filtro binario de 30 excede 0,0663468.

## 5. Acoplamiento entre padres

Todos tienen a≡1 mod 9. Tomar el mismo n en coordenadas ternarias (n−1)/9 para ambos padres. Cada t correspondiente es uniforme por ser 65536 una unidad. Si (l,c) de §2 coincide, cualquier éxito por esa raíz se reproduce en el otro padre a igual presupuesto, porque U es exactamente la misma función de n. Esto compara **conjuntos de residuos** y sus densidades, sin identificar enteros positivos de progresiones disjuntas.

Sea Sₐ(q) el conjunto aún vivo. Definir E como cota del coste de todos los cruces hasta 24 por raíces de A ausentes en el rival a, y L como cota de los éxitos nuevos del rival después de 24 por raíces ausentes en A. Para E se usa §3 sin filtrar por B y se suman sólo cruces hasta 24. Para L se usan §§3–4, conservando todos los vetos del rival hasta B. Las raíces sin enumerar se incluyen en las cotas mediante el potencial anterior a la raíz. Para q≥24,

    s_A(q)−sₐ(q)
      ≤ P(S_A(q) \ Sₐ(q))
      ≤ P(S_A(24) \ Sₐ(24)) + L
      ≤ s_A(24)−sₐ(24)+E+L.

La última desigualdad usa P(Sₐ(24) \ S_A(24))≤E. Si b₀ es la cota inferior del piloto en §4, al multiplicar por los pesos queda

    32768 (Rₐ(q)−R_A(q))
       ≥ (wₐ−w_A)b₀ − wₐ(s_A(24)−sₐ(24)+E+L).

El [certificado racional](evidencia/comparacion24.csv) y [sus decimales](evidencia/comparacion24.txt) dan el margen menor con 68347, superior a 0,0000375378. No se supone que el rival más cercano deba ser el mismo para cada q.

## 6. Aplicación distinta al cruce fino del piloto

En este ensayo sí se permiten las 14 cifras adicionales del [paso 30](CRUCE30.md) sólo en A. En cada una de las 1613 ramas se multiplican sus cinco indicadores de sitio por los pesos de §2 sobre t módulo 3¹⁴. La [proyección](control/proyeccion.py) usa el desarrollo binario de cada peso para sumar por intersecciones. El complemento de los cubiertos en 16 a 14 cifras contiene todos los pesos positivos. Se coteja la distribución anterior de las cinco categorías y el total de cada fila. [Tabla](evidencia/proyeccion24.csv) y [resumen](evidencia/proyeccion24.txt).

Aplicar los mismos coeficientes de continuaciones del [cruce anterior](CRUCE30.md) a esta nueva tabla deja una fracción de 0,06674974799385 en H=30, D=0. En H=8192, D=6 pasa de 1,96400703329410·10⁻¹²⁸ a 1,94008804744103·10⁻¹²⁸, una reducción relativa del 1,2178666 % con mejora en las 1613 ramas. [Fracciones](evidencia/combinado24.csv) y [decimales](evidencia/combinado24.txt). El tamaño del residuo sigue siendo estrictamente positivo. Estas cuentas no dan la probabilidad de falsedad de Collatz.

Para reproducir, usar [comprobar.sh](comprobar.sh) con `local` para Lean, `comparar` para las cotas desde el censo guardado, `exceso` para ambos censos, las cotas y la proyección, y `gmp30` para los dos cruces a largo plazo.
