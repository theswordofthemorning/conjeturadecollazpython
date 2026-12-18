# Cuánta masa de una clase se ve en G59

**Respuesta a la hipótesis de Victus3** · 18 de diciembre de 2026

La equivalencia propuesta vale. Se obtiene incluso un límite y el factor que separa las frecuencias de la red de las densidades verdaderas. Es una deducción escrita bajo la [cobertura de 58](../RED_BASE.md), certificada por cómputo entero. Usa los teoremas de densidad y descenso indicados abajo. Falta demostrar que el límite de los máximos pendientes es cero. Los datos de la red finita no permiten suponerlo.

## Convenciones y resultado

Trabajamos en positivos con el atajo T, mitad si es par y (3x+1)/2 si es impar, prolongado tras 1. Una clase A reúne los positivos que se encuentran a dos fechas independientes. Llamamos m(A) a su mínimo, p(A) a su densidad, P(t)=212383+589824t y X(t)=574085+1594323t=T¹⁶P(t). Un índice empieza en cero. Una unidad es un entero no divisible por tres. Toda órbita desde X se compone de unidades.

En G59(N) un vértice t<N tiene la lista de sitios TʲX(t) para 0≤j≤59. Se unen listas que se cortan. Un componente C vota con su cardinal, tiene raíz a=min C y mínimo visible v(C) entre los sitios y sus inversas impares (2y−1)/3 cuando y≡2 mod 3. Se dice pendiente si v(C)≥P(a). Una arista conserva la clase verdadera.

Poner W={A | m(A) pertenece a P}. Para un umbral entero g(N)→∞ con g(N)/N→0, existen los siguientes límites. La misma constante κ aparece en todos.

| Estadística dividida por N | Límite |
|---|---|
| Tamaño del componente de cualquier índice fijo t | κ p(A(X(t))) |
| Votos de todos los componentes de al menos g(N) índices | κ |
| Votos pendientes de componentes de al menos g(N) índices | κ ∑_{A∈W} p(A) |
| Tamaño del mayor componente pendiente | κ sup_{A∈W} p(A) |

El máximo y el supremo valen cero para una colección vacía. Aquí 2⁻⁵⁹≤κ≤1−1/(3·2⁵⁹). Por tanto **retirar el padre equivale a que el máximo pendiente dividido por N tenga límite inferior cero**. También se puede dividir la tercera estadística por la segunda y obtener directamente la masa de la marca de Victus2. Sirven tanto la longitud binaria de N como ⌊√N⌋+1.

## 1. Densidad y alturas

Por [meet_above y controlled_descent](https://github.com/anotb/collatz-density-local/blob/13d5a77337e26bec24e11c0b70c441deddf3a15c/Level/Descent/Results.lean) cada A tiene p(A)>0, igual en toda progresión fija. Usar cota inferior cero en meet_above. Los relojes ordinario y abreviado dan la misma relación de encuentro. Una ventana proporcional fija de la progresión hereda la densidad por diferencia de conteos. Las clases que contienen un positivo <2^(312j) forman una colección finita. Su complemento tiene densidad superior a lo sumo 2^(40−j) en los naturales. De ahí ∑ p(A)=1.

Usamos el siguiente lema de Victus2, análisis 06. Para ε,δ>0 se pueden tomar B,J fijos para que salvo εN índices t<N, X(t) llegue a un b<B y todos sus sitios desde J hasta esa primera llegada sean <δN, para todo N suficientemente grande.

Para verificarlo, fijar c=1594324, X(t)≤cN. Tomar j fijo con c·2^(40−j)<ε/3 y 64/⌊√(2ʲ)⌋<γ/(4 ln 2), donde γ=ln(4/3)/3. En la trayectoria ordinaria, hasta la primera entrada bajo B=2^(312j), controlled_descent da

    ln Cⁱ(X(t)) ≤ (1+64/⌊√(2ʲ)⌋) ln(cN) + 2²³·4ʲ − γi

salvo εN/3 índices. La primera entrada es sitio del atajo, pues el sitio omitido tras un impar es mayor. El reloj ordinario es al menos el abreviado. Para fechas abreviadas desde h=⌊(log₂ N)/2⌋ la cota es ln N−Ω(ln N)+Oⱼ(1). Antes de h, si wᵢ es el número de entradas impares en i pasos,

    TⁱX ≤ 3^wᵢ X/2ⁱ + (3/2)ⁱ − 1.

El último sumando es o(N). Las paridades son equiprobables en cada período de 2ʰ índices por la pendiente impar de X y la biyección binaria de T. Queda un período incompleto de tamaño o(N). La fracción en períodos completos que en alguna fecha entre J y h tiene 3^wᵢ/2ⁱ ≥ δ/(2c) se acota por

    √(2c/δ) ∑_{i≥J} [(1+√3)/(2√2)]ⁱ,

aplicando Markov a la raíz cuadrada. Se elige J fijo y, finalmente, N grande. No se exige control después del primer ingreso.

## 2. Dos hechos finitos

Sea E_N la unión de las listas recortadas a las fechas 0 a 58. Contiene toda unidad y con 2⁵⁸y<X(N). En efecto, la cobertura da X(s) con TⁱX(s)=y para algún i≤58. Como Tz≥z/2, X(s)≤2⁵⁸y y s<N.

* Si un segmento orbitario tiene todos sus sitios en E_N, cualquier lista que lo empieza puede enlazarse con cualquier representante de su extremo. Dos sitios consecutivos se enlazan usando un representante del primero y dando un paso más, permitido hasta 59. En el sitio común se puede cambiar libremente de representante.
* La primera salida de E_N, como **valor** o como ausencia, es constante en cada componente. Para dos listas que se cortan, los sitios anteriores al corte están cubiertos y el futuro desde el corte coincide. Para un valor exterior dado, a lo sumo K_J=2^(J+1)−1 índices salen en fecha ≤J por ese valor. T tiene a lo sumo dos preimágenes y X es inyectiva.

Fijar en cada A un índice t_A con X(t_A)∈A, que existe por la densidad positiva. Escribir C_A(N) para su componente cuando esté presente. Dos índices fijos de A comparten C_A(N) desde algún N en adelante. Basta cubrir los dos segmentos finitos hasta su encuentro.

El mínimo m=m(A) es impar. Si es unidad se puede exhibir m directamente. Si 3 divide m, Tm es unidad de resto 2 y exhibe m mediante la inversa impar. En ambos casos el sitio elegido se conecta con X(t_A) por dos segmentos finitos de unidades. Para N grande v(C_A(N))=m, pues ningún candidato visible sale de A. Si m=P(s), el índice fijo s está ya en ese componente y es la raíz. Si m no está en P, es estrictamente inferior a P(a). Así la etiqueta de C_A(N) acaba siendo exactamente la pertenencia de A a W.

## 3. El factor común

Sea H_J(N) el conjunto de t<N cuyos sitios desde 0 hasta J pertenecen a E_N. Para cada J fijo tiene una densidad κ_J y, para toda A fija,

    |H_J(N) ∩ {t | X(t)∈A}| / N → κ_J p(A).

En detalle, fijar una fecha i≤J y t módulo 2ⁱ. Entonces TⁱX(t) es afín en el cociente de t. Un representante TˡX(s), 0≤l≤58, s<N, se describe de igual modo fijando s módulo 2ˡ. Si s=2ˡv+r, TˡX(s)=TˡX(r)+1594323·3^w v con w fijo. Igualar los dos sitios impone una congruencia fija y las dos desigualdades 0≤2ˡv+r<N. Después de sustituir v, los límites para t son αN+O(1) con α racional. La unión en l,r y la intersección en i son finitas. Se parte por un módulo común y los finitísimos extremos. Los O(1) no influyen y cada pieza de longitud proporcional tiene la densidad de A. Esto demuestra la fórmula sin asumir independencia aleatoria de clases.

Las κ_J decrecen, sea κ su límite. Para cada J fijo, entre los índices de C_A(N) a lo sumo K_J quedan fuera de H_J(N), por la primera salida. Recíprocamente, aplicar el lema de alturas con δ=1594323/2⁵⁸. Los índices buenos de H_J(N) alcanzan b<B enteramente dentro de E_N. Para los finitísimos b que son unidades, fijar los segmentos hasta encontrarse con X(t_{A(b)}). Todos caben en E_N para N grande. Por tanto, salvo εN excepciones **en total**, los buenos de H_J(N) están en C_{A(b)}(N). Se puede aumentar J. Para cada A, el límite superior de |C_A(N)|/N es a lo sumo κ_J p(A) para todo J, y el inferior es al menos κ p(A)−ε. Esto prueba la primera línea.

## 4. Componentes crecientes y clasificación del mínimo

Fijar ε y la colección finita S de clases de los b<B anteriores. Agrandar J hasta que κ_J≤κ+ε. Fuera de los C_A(N) de S, los componentes de tamaño ≥g(N) aportan a lo sumo

    εN + K_J N / g(N)

votos. El primer término cubre los que están en H_J(N) y fallaron el lema. El segundo cuenta salidas tempranas, a lo sumo K_J por componente. No se multiplica ε por el número de clases. Se puede ampliar S hasta que ∑_{A∉S}p(A)<ε. Todos sus C_A(N) tienen límite relativo positivo por el apartado 5 y, por ello, superan g(N) para N grande. Sus etiquetas ya son correctas. Sumar sobre S y hacer ε→0 prueba las líneas segunda y tercera. Para el máximo, los componentes pequeños aportan menos de g(N) cada uno y el máximo fuera de S entre los grandes se acota por su suma. Dentro de S se pasa al límite en un máximo finito. Cada A fija da la cota inferior correspondiente.

## 5. Límites explícitos para κ y un error de conteo que evitar

En el modelo de J pasos fijos, tomar U uniforme en [0,1], límite de t/N, independiente de la palabra de paridades. Con Rᵢ=3^wᵢ/2ⁱ y R₀=1, los Rᵢ forman una martingala positiva de media 1. Para U max_{i≤J} Rᵢ < 2⁻⁵⁸, todos los sitios están cubiertos por el criterio de altura del apartado 2, salvo la frontera de medida nula. La desigualdad maximal de la martingala se obtiene deteniéndola al primer cruce y usando positividad. Al integrar en U se obtiene uniformemente

    κ_J ≥ ∫₀^{2⁻⁵⁸} (1−2⁵⁸u) du = 2⁻⁵⁹.

Por el contrario, si t/N>2/3 y X(t)≡−1 mod 2⁵⁹, los 59 pasos son impares y T⁵⁹X(t)=(3/2)⁵⁹(X(t)+1)−1. Este valor supera (3/2)⁵⁸(X(N−1)+1)−1 y queda fuera de E_N. La condición de paridad selecciona exactamente un índice por período de 2⁵⁹. Así **κ≤1−1/(3·2⁵⁹)**.

Una lista distinta puede unirse y salir después de 59. La salida temprana no implica aislamiento. El teorema no predice que la fracción bruta de votos pendientes tienda a cero. El umbral creciente del apartado 4 evita confundir fragmentos de salida temprana con una clase verdadera.

## 6. Una sola red mide a los 6800 padres

En la misma prueba, la ley de v(C) sobre los votos de componentes de al menos g(N) índices converge **en variación total** a la ley de m(A) con pesos p(A). En efecto, para cualquier conjunto de mínimos se puede sumar primero sobre la misma colección finita S del apartado 4. El error sobre S se acota por la suma de los valores absolutos de los errores de tamaño. Fuera de S sirve la misma cota uniforme de votos. Dividir por el total de votos grandes, asintótico a κN>0. La cota vale también al tomar supremo sobre el conjunto de mínimos elegido.

Así se pueden clasificar simultáneamente todos los padres por el residuo de v(C) módulo 589824, **aunque las listas de partida sean sólo las de 212383**. El residuo de m=1 se contabiliza aparte para no confundir la clase de 1 con mínimos mayores. La masa límite de un padre es cero si y sólo si se retira, por positividad de cada p(A). El argumento no ofrece un tamaño N en el que un cero experimental garantice el cero límite.

Otras dos lecturas del mismo corte son útiles para distinguir las dos clases de posible obstrucción.

* Entre los votos grandes la fracción en componentes con salida de E_N tiende a la masa de las clases sin ciclo. Para cada clase fija con ciclo, el futuro de X(t_A) es finito como conjunto y desde algún N queda en E_N. Una trayectoria sin ciclo sale de todo E_N finito. Aplicar de nuevo la aproximación sobre S.
* Sea C₀ el componente de t=0, que pertenece a la clase de 1. Entonces

      N⁻² ∑_{C≠C₀}|C|² → κ² ∑_{A≠A(1)}p(A)².

  Los componentes de menos de g(N) aportan a lo sumo g(N)/N al primer miembro. Para los demás usar el apartado 4, observando que (|C|/N)²≤|C|/N. El límite es cero si y sólo si todos los positivos llegan a 1. Equivale a medir la probabilidad de que dos sorteos independientes y uniformes de índices se conecten fuera del componente de la base.

## 7. Aproximación finita del factor de la red

Para J′>J, una pérdida entre H_J y H_{J′} implica que en alguna fecha i entre J+1 y J′ falla la cota de altura de la cobertura, o sea U Rᵢ≥2⁻⁵⁸ en el modelo finito del apartado 5. Por la desigualdad de Markov sobre √Rᵢ y la independencia de las paridades en toda longitud fija,

    0 ≤ κ_J − κ_{J′} ≤ 2²⁹ ∑_{i=J+1}^{J′} rⁱ,     r=(1+√3)/(2√2)<1.

Tomar J′→∞ da un error a lo sumo 2²⁹ r^(J+1)/(1−r). Esto hace computable κ mediante las particiones racionales del apartado 3. La cota se refiere a las constantes asintóticas. No controla la velocidad a la que un mínimo individual se hace visible en C_A(N).

## Alcance

La prueba depende de la cobertura universal en 58 pasos. La [equivalencia de cadenas sin corte](../RedBase.lean) está en Lean bajo esa hipótesis. [Corte.lean](lean/Corte.lean) formaliza el enlace con el mapa detenido. La constante κ y los argumentos de densidad y de paso al límite son pruebas escritas. Los [controles del relevo](INFORME.md) contrastan el modelo finito.
