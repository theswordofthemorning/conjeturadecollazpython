# Ratón y Leonas · Cuánto sube cada padre antes de encontrar un menor

18 de diciembre de 2026 · [Positividad](INCLINACION.md) · [Comparación física](VENTANA.md) · [Red](MASA_G59.md)

## 1. Qué se mide

En los positivos usar T(n)=n/2 para n par y (3n+1)/2 para n impar, incluso tras 1. Se fija cualquiera de los 6800 padres n=a+589824v con v≥0 entero. Se parte de la fecha 0. Sea J la primera fecha en que Tʲn es alcanzado por un m con 0<m<n a cualquier fecha d≥0. El visitante puede tardar mucho más que el origen. J₃ es la fecha del [primer certificado de tres sitios](PLAZO.md), contado desde 16. Sea Dₙ el primer descenso estricto por debajo de n. Se toma ∞ para una fecha inexistente.

Para cada reloj U denotar por H(U) el supremo de Tⁱn/n sobre 0≤i≤U. Sea h(n) la menor altura máxima, en enteros y sobre **las dos rutas**, entre las reuniones con un menor. Incluye ambas fuentes y el destino y se toma ∞ si no hay reunión. Es la altura de [Weaver 213, §1](https://rstation.ai/problems/collatz/papers/213/v1).

Sea N→∞ y K=K(N)→∞ real. Se cuentan los n del padre en [N,2N) y se divide por el número de n del padre en ese intervalo. Escribir k=⌊log₂ N⌋, α=log₃2, δ=H₂(α)=0,9499555… en bits y

    F(k)=2^((δ−1)k)/(k+1)^(3/2).

**Teorema.** Si K F(k)→0, cada una de las condiciones

    H(J₃)>K,    H(J)>K,    h(n)>Kn

tiene frecuencia relativa asintótica a

    Λ pₐ c★ / K.                                                        (1)

Se puede sustituir > por ≥. Para H(Dₙ)>K vale la misma fórmula con dₐ en lugar de pₐ. También vale (1) si para J o J₃ se exige alcanzar la altura **antes** del certificado. A K fijo las densidades relativas existen. Al hacer K→∞ en esas densidades se obtienen las mismas equivalencias.

Las constantes no dependen de N ni de K. Se usa la ley P★ de [Inclinación](INCLINACION.md) con probabilidad impar 3/4 **después** de los 16 pasos fijos. Si Gᵢ=3^wᵢ/2ⁱ, con wᵢ el número de entradas impares desde n, entonces

    Λ=G₁₆,    pₐ=P★(J=∞ en el ensayo afín),    dₐ=P★(Gᵢ≥1 para todo i).

Tenemos 0<pₐ≤dₐ≤1, pues un precio inferior a uno en una fecha fija da una visita afín en ella. En un paseo independiente con el mismo sesgo, desde 0, sean los incrementos ln(3/2) y −ln 2 y sea Z el primer valor estrictamente positivo. Poner

    c★=(1−E★ exp(−Z))/E★ Z.

Es un factor común en (2/3,1). La prueba es escrita. El límite es simultáneo hasta K=o(N^(1−δ)(log N)^(3/2)), con constantes de la población fijada. En particular una mayoría de casos ya filtrados puede coexistir con subidas de cualquier factor prefijado sin encuentro previo en **cada** padre.

## 2. Cruce de la pendiente

Desde X=T¹⁶n los bits justos y los restos ternarios uniformes de v dan la ley de densidad P. Para K mayor que todos los precios de los primeros 16 pasos, usar

    τ=primera fecha i con Gᵢ≥K.

Al parar en τ, la razón de probabilidades P★/P es G_τ/Λ en cada palabra. Bajo P★ la deriva ν=(3/4)log₂3−1>0 en bits hace τ finito casi seguramente. Para cualquier suceso A observado al parar, incluso si usa los restos ternarios independientes,

    K P(τ<∞, A) = Λ E★[1_A K/G_τ].                                     (2)

El exceso ln(G_τ/K) se mide entre los récords estrictos de la marcha en logaritmos naturales después de 16. Sus alturas incrementales son copias independientes de Z y 0<Z≤ln(3/2). No hay malla aritmética. El soporte contiene ln(3/2), ln(9/8) y 2ln(9/8), usando respectivamente I, PII y PPIIII, y los dos primeros son inconmensurables por factorización.

Por el [teorema de renovación de Blackwell, Gallager 4.6.2](https://ocw.mit.edu/courses/6-262-discrete-stochastic-processes-spring-2011/931ffa0940899c27f34b71ad64fd2bb0_MIT6_262S11_chap04.pdf#page=37),

    E★[K/G_τ] → c★.

En detalle, con x=ln(K/Λ), integrar f(x−s) respecto de la medida de renovación en 0≤s<x, donde f(u)=E★[exp(u−Z) 1_{Z≥u}] para 0<u≤ln(3/2) y cero fuera. Es la cuenta del último récord anterior a x, admitiendo llegada exacta en el siguiente. La función es acotada e integrable por Riemann. Las masas de intervalos de largo fijo convergen al largo dividido por E★Z y los átomos en x+O(1) son o(1), acotándolos por intervalos arbitrariamente cortos. Las sumas escalonadas dan el límite ∫f/E★Z.

El mismo límite vale al condicionar en cualquier prefijo fijo y en los restos ternarios, reiniciando desde la última altura del prefijo. Por aproximación con sucesos cilíndricos y K/G_τ≤1, para todo suceso fijo A de la ley inclinada,

    E★[1_A K/G_τ] → c★ P★(A).                                         (3)

No hace falta que A sea observable en τ para (3). En (2) sí se respeta la parada. Por ejemplo, para r≥0 fijo el suceso J>τ+r se observa r bits después y se integra la continuación bajo P. **No se inclinan gratuitamente esos r bits.** Si B es el fallo J≤τ+r con J>τ, su probabilidad condicionada en el pasado y los restos con los r bits justos cuesta a lo sumo 2ʳ veces la de los mismos bits inclinados. Bajo P★, P★(τ<J≤τ+r)→0 por convergencia dominada. Así se puede sustituir J>τ en (2) por J>τ+r y se conserva el límite Λ pₐ c★ por (3). Lo mismo ocurre para la barrera de precios y dₐ.

Además, si K F(k)→0, bajo P★ se tiene P★(τ>k/2−r)→0 para cada r fijo. En efecto log₂ K≤(1−δ)k+O(log k), y ν/2>1−δ. Basta la ley de los grandes números a fecha ⌊k/2⌋−r. En (2) excluir esas llegadas tardías cuesta o(1) en el lado derecho. Se admite igualmente sustituir K por K(1+o(1)).

## 3. Cota superior en enteros

Un hecho de [Ventana, §2](VENTANA.md#2-una-cota-con-desplazamiento-incluido) es que, entre O(N) orígenes de tamaño comparable con N, los que se mantienen por encima de una fracción fija de N hasta la fecha i≤k son O(NF(i)). Se usa la barrera de precio a altura logarítmica acotada y la biyección de paridades módulo 2ⁱ. Por tanto se pueden omitir a coste o(N/K) los n con Dₙ>k.

Antes de la primera bajada, en i≤k pasos, se cumple

    Gᵢ ≤ Tⁱn/n ≤ Gᵢ exp(k/(3N)).

Si h(n)≥Kn o H(J)≥K debe darse H(Dₙ)≥K, pues la propia caída sirve de reunión. Lo mismo para J₃ cuando Dₙ≥16. Los primeros 16 pasos son insuficientes para las alturas consideradas. Por tanto hay cruce de pendiente a nivel K exp(−k/(3N)) antes de k o en k. Para el descenso es también necesario no haber bajado antes del cruce. Para los otros tres ensayos es necesario no tener reunión con ambos relojes ≤b, para cualquier b fijo y K grande. Tal reunión limitaría ambas alturas a un múltiplo fijo de n y daría J₃≤max(b,16). La condición a b fijo se lee en progresiones, con las igualdades resueltas por los términos independientes. Para Dₙ se exige análogamente la barrera hasta b.

Para los cruces después de k/2 y hasta k, cada palabra con el prefijo prescrito tiene a lo sumo C N/2ⁱ representantes en el intervalo. Al sumar las palabras detenidas, el último párrafo del apartado 2 da o(N/K) orígenes. Para las fechas anteriores, imponer la prueba a b fijo cuesta sólo un módulo ternario fijo adicional. El error de redondeo relativo por clase es O_b(2^(k/2)/N). Aplicando (2) y (3) al ensayo fijo y haciendo b→∞ se obtiene la cota superior de (1). La unión de los ensayos finitos contiene toda reunión afín de relojes finitos.

## 4. Cota inferior y visitantes cortos

Para el descenso basta exigir τ≤k/2 y Gᵢ≥1 hasta τ. Cada palabra detenida conserva la barrera física y cruza estrictamente Kn por el término aditivo positivo. El conteo da la constante dₐ por (2) y (3) con error de redondeo relativo o(1).

Para los demás ensayos se va a evitar toda visita central hasta t=τ+r, con r fijo. Tomar B entero que crezca a infinito tan despacio que

    B=o(k),    L=k−B,    K F(L)→0.

Cuando K<k⁴ exigir además B≥3log₂ k, posible por la caída exponencial de F. Exigir t≤k/2 y que en el centro y=Tᵗn **no** haya visita afín de reloj ≤L. En la ley P este suceso incluye J>τ+r con la misma restricción de tiempo y τ finito. Por el apartado 2 su probabilidad es al menos (Λ pₐ c★−o(1))/K.

Para t fijo y cada palabra, la condición cuesta un módulo total ≤C·2ᴸ. En efecto, en una visita afín más corta de largo d≤L y peso l, el último paso al invertir es impar si d>0 y antes del mismo la ganancia no excede Gₜ. Por ello

    l−wₜ ≤ α(d−t)+(1−α) ≤ α(L−t)+(1−α).

Para d=0 sirve la última cota. La palabra del origen ya fija wₜ cifras ternarias de y. Dentro de la clase binaria la pendiente en el parámetro libre es una unidad ternaria por 3^(wₜ+2). Bastan como máximo ⌊α(L−t)+1−α⌋ cifras adicionales, además del módulo del padre y de 2ᵗ. En los empates se comparan desplazamientos fijos. Las palabras son disjuntas porque τ es la primera llegada. Contar enteros en esas progresiones pierde a lo sumo un error relativo O(2^(−B)) sobre la masa del suceso.

Entre los supervivientes afines, Gᵢ≥1 hasta t, ya que una caída de precio produciría visita de longitud ≤t. De ahí Tⁱn≥n. Si a pesar de ello hay visita física de reloj ≤L tomar la más rápida desde m<n, con palabra V de largo d. Por minimalidad toda etapa posterior al arranque es ≥n. Escribir

    G=G(V)/Gₜ=3^(l−wₜ)/2^(d−t),    G(m+q(V))=n+q(U),

siendo U la palabra de n. La legalidad física implica la ternaria. Sólo puede ser G<1. En particular d>0 pues y≥n. Como en [Ventana, §5](VENTANA.md#5-pasar-del-signo-de-la-pendiente-al-signo-físico-con-kk), m≥N/2 para N grande y los precios parciales de V son ≥1/2 por el producto de los factores de corrección. Así q(V)≤2d/3, pero

    q(V) ≥ n(1−G) ≥ 2^(k−1−|d−t|) ≥ 2^(min(k/2,B+t)−1).

La segunda desigualdad sale de restar las potencias enteras cuando el cociente está entre 1/2 y 1, y es inmediata por debajo. La última cota supera 2k/3, pues si K≥k⁴ ya t≥log₂ K por el cruce y si K<k⁴ se usó B≥3log₂ k. No quedan tales discrepancias.

## 5. Quitar el plazo del visitante sin perder un factor k

En la población del apartado 4 el centro y **identifica al origen**, incluso entre fechas t distintas. Si dos n diesen y, el menor sería visitante del mayor con reloj ≤k/2. Además

    2^(−r)KN ≤ y ≤ Cᵣ K N,

por el cruce, su exceso inferior a un factor 3/2 y el control físico hasta t.

Apartar los n que antes de cumplir k pasos nunca bajan de N, a coste O(NF(k)). En los demás se llama salida a la primera bajada de N después de y. Fijar H entero grande. Apartar también aquellos en que, desde y y **antes** de esa salida, se observa un valor ≥2^(−r)KN con retraso i≥H. Para contarlos basta exigir una pendiente ≥cᵣ>0 en esas i letras por la cota superior en y y el producto de correcciones sobre el piso N. Las palabras combinadas hasta t+i tienen largo ≤k. En cada una el conteo es ≤C N veces su masa de bits justos, absorbiendo el prefijo de 16 letras. La masa de cruzar es ≤Λ/K por (2) y los i bits posteriores a t son independientes antes de filtrar. Markov con la raíz cuadrada del multiplicador da un coste total

    ≪ᵣ (N/K) Σ_{i≥H} [(1+√3)/(2√2)]ⁱ.                               (4)

Tomar ahora, si existe, el visitante más rápido m de y. Tiene reloj d>L, arranca en [N/2,2N) y permanece ≥n desde el primer paso hasta y. Hay O(NF(L)) posibles m. **Para un m dado quedan a lo sumo H objetivos.** En efecto, todos están antes de la primera bajada de N desde la fecha 1. Tomar el primero en ese recorrido. Por el descarte (4) ningún otro puede estar a distancia ≥H de él, pues todos alcanzan 2^(−r)KN. La inyectividad anterior evita un factor por las posibles fechas de origen.

Se pierden por ello a lo sumo O(H N F(L))=o(N/K) orígenes para H fijo. Hacer H→∞ en (4). Se ha demostrado la cota inferior con J>τ+r, lo cual fuerza h(n)>Kn y H(J)>K aun si se excluye el instante exacto del certificado.

Para J₃, si ya hay certificado en τ o antes y no hay visita central hasta τ+r, la [conservación de la terna](../TRES_SITIOS.md) exige al menos r−1 impares consecutivos desde el centro en τ, para r≥2. El coste de estos bits justos es O(2^(1−r) N/K) por (2) y el conteo de palabras de largo ≤k. Hacer r→∞ al final da la misma cota inferior. Esto completa la prueba en intervalos, tanto para > como para ≥.

## 6. Densidades y alcance

A K fijo la densidad de cada ensayo existe. Para J y J₃, una fecha fija se trata por [imagen pequeña](../../revision20261209/VISITAS_SIN_TOPE.md) y los empates del precio por los términos independientes. Se puede truncar la fecha del origen porque la densidad superior de Dₙ>b es O(F(b)). Para h se pueden truncar ambos relojes. En efecto, si la fecha de origen en una reunión de pico ≤Kn es tardía pero Dₙ≤b, el pico del descenso ya es admisible y da testigo corto. Si se llega a un sitio de fecha ≤b con visitante tardío y sin visitante corto del mismo tope, truncar la ruta en su último valor <n antes del sitio, o usar el propio sitio si es menor. El segmento restante tiene largo superior al plazo y conserva el tope. Parte de un entero comparable con n y hasta la llegada permanece ≥n después del primer paso. Aún más directamente, si no hay visita corta de altura admisible, la llegada pertenece a la imagen a la fecha de truncación de algún entero ≤Kn, tomando el tramo final. La densidad de esa imagen tiende a cero al crecer el plazo por el mismo lema de imagen pequeña. Cada sitio a fecha de origen acotada es inyectivo por palabra. Para ambos signos de la comparación del pico se aplica el argumento con el tope estricto o inclusivo. Pasar de octavas a densidad natural se hace por suma geométrica. El equivalente en las densidades fijas sigue del teorema simultáneo escogiendo para cada K una octava suficientemente grande.

La prueba controla el número de trayectorias muy altas sin compañero temprano. En particular el caso de una altura fijada de antemano no puede retirar ningún padre. Una cota de cola que tiende a cero al aumentar K sigue admitiendo un mínimo aislado sin compañero a ninguna altura. La [prueba de positividad](INCLINACION.md) no decide la existencia de ese mínimo.
