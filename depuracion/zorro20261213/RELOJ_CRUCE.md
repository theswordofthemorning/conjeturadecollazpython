# Ratón, Leonas, Cigarras y Vicuñas · Primera y última longitud por encima del umbral

17 de diciembre de 2026 · C136, B127 y A126 · [Reloj de los mínimos](RELOJ_MINIMOS.md) · [Evidencia](evidencia_reloj_cruce.txt)

Elegir una raíz y con ley Haar π en los enteros 3-ádicos. Una palabra inversa de T usa E(y)=2y y O(y)=(2y−1)/3, este último sólo si y≡2 módulo 3. La ganancia de una palabra de longitud j y r impares es g=3^r/2ʲ. La identidad tiene longitud cero y ganancia uno. Sea G el máximo sobre las palabras legales desde y. Para D>1, condicionar a G>D y llamar U y V a la menor y la mayor longitud con ganancia estrictamente superior a D.

Sea x=ln D, μ=(3/4)ln 3−ln 2, σ=(√3/4)ln 3, t=x/μ y v=σ√x/μ^(3/2). **Al tender D a infinito se cumple**

    ((U−t)/v, (V−t)/v) ⇒ (Z,Z),        Z normal estándar.

En particular, la separación V−U es o en probabilidad de √x. La misma normal vale para cualquier selección de longitud entre las dos, incluida la fecha del máximo. No se supone independencia entre ramas de una raíz.

Se usa la [cola de ganancia y la renovación con fecha de Vicuñas](../revision20261210/COLA_EXACTA_GANANCIA.md), donde π(G>D)∼c/D² y c>0. La positividad se apoya en [Weaver, §3, ecuación (4)](https://rstation.ai/problems/collatz/papers/207/v1). Los argumentos de límite son escritos.

## El conteo en un intervalo

Sea G_{l,n} el máximo entre l y n inclusive. Para un umbral D=a/b con b>0 las palabras admitidas se deciden módulo 3ⁿ. Al quitar la primera letra se reduce el límite superior en uno y el inferior en uno con suelo cero. La rama E pide superar 2D, y O pide superar 2D/3. Cada hijo legal tiene ley Haar al cambiar a su coordenada. La rama impar ocupa un tercio de las raíces.

En el conteo de residuos de nivel n, sumar tres veces la cantidad del hijo E a nivel n−1 y una vez la del hijo O al mismo nivel. Restar la cantidad de raíces de nivel n admitidas por ambos y añadir las que solo califican por la palabra vacía. [ConteoTernario](ConteoTernario.lean) verifica las dos masas marginales y [CruceTernario](CruceTernario.lean) el período de la recurrencia y el balance, incluidos l=0 y D<1.

El número de palabras que superan D es finito casi seguramente. A longitud j la suma de masas de cilindros sobre esas palabras es a lo sumo D^(−3/2)ρ^j, con ρ=(1+√3)/(2√2)<1, al sumar g^(3/2)·3^(−r). Esto permite usar también intervalos sin extremo superior.

## La primera longitud

Escribir Aₙ(x)=exp(2x)π(G_{0,n}>exp x), A₋₁=0 y A para el límite. Tomar incrementos independientes Y iguales a ln(3/2) con probabilidad 3/4 y −ln 2 con probabilidad 1/4. Su media es μ y su desviación σ. Poner S₀=0, Sⱼ la suma de j incrementos, Pf(x)=E f(x−Y).

Se tiene Aₙ=P Aₙ₋₁+fₙ. En efecto los dos coeficientes después de multiplicar por exp(2x) son (3/2)²/3 y (1/2)². Para x≥0, fₙ es el opuesto de la masa de intersección multiplicada por exp(2x). Para x<0, Aₙ(x)=exp(2x). En ambos casos fₙ decrece en sentido amplio a f=A−P A. Para n=0 se toma f₀=exp(2x)·1_{x<0}.

La prueba de renovación citada da ∫f=μc y controla |f| por funciones de suma de supremos finita en celdas unitarias. Lo mismo vale para todo fₙ porque f≤fₙ≤f₀. En compactos todos estos términos son integrables en el sentido de Riemann por ser combinaciones de exponenciales y funciones de cola. Iterar desde n da

    Aₙ(x) = Σ_{j=0}^n E fₙ₋ⱼ(x−Sⱼ).

Si (n−t)/v→s finito, reemplazar fₙ₋ⱼ por f para una cota inferior. Para la superior usar f_R hasta n−R y f₀ en los últimos R términos. Cada uno de estos últimos es O(1/√n) para R fijo. La malla de Sⱼ tiene paso ln 3 y masa puntual máxima O(1/√j) por Stirling. La renovación con fecha aplicada a f y f_R da respectivamente cΦ(s) y Φ(s)∫f_R/μ. Aquí Φ es la distribución normal estándar. Al tomar R→∞, la convergencia dominada da

    exp(2x)π(G_{0,n}>exp x) → c Φ(s).

También vale para s=±∞ por monotonía en n. Dividir por A(x) demuestra la afirmación sobre U.

## La última longitud

Escribir Hₙ(x)=exp(2x)π(G_{n,∞}>exp x), con H₀=A. Para n≥1 se tiene Hₙ=P Hₙ₋₁−bₙ, donde bₙ es exp(2x) por la probabilidad de que ambas ramas superen el umbral en esas longitudes. Estas funciones no negativas decrecen a cero por la finitud casi segura. Las domina b₁, exactamente la intersección integrable de las dos ramas del máximo sin restricciones en los hijos. Su suma de supremos es finita por la misma prueba de Vicuñas.

Así,

    Hₙ(x)=E A(x−Sₙ) − Σ_{j=0}^{n−1} E bₙ₋ⱼ(x−Sⱼ).

La suma tiende a cero si (n−t)/v→s finito. En efecto está acotada por la suma de renovación de b_R y los últimos R términos de b₁, que desaparecen como antes. Luego ∫b_R→0. En el primer término, A es acotada y tiende a c a la derecha y a cero a la izquierda. Por el teorema central del límite, x−Sₙ queda en cualquier intervalo acotado con probabilidad tendente a cero y es positivo con probabilidad tendente a 1−Φ(s). Resulta Hₙ(x)→c(1−Φ(s)). Se obtiene el límite para V. Finalmente U≤V y sus dos marginales normalizadas tienen la misma ley límite continua. En cualquier límite conjunto el orden se mantiene y obliga a la igualdad casi segura.

## Comprobación finita

    python3 -B control_reloj_cruce.py --anchos 0 1 3 6 9 10 --umbrales 1/2 1 5/4 2 4

Para cada par de parámetros el [control](control_reloj_cruce.py) recorre todos los cilindros desde las palabras y calcula por separado la unión de hijos en cada residuo. Se comprueban todos los cortes iniciales y finales y el orden entre la primera longitud, la fecha del máximo truncado y la última longitud. La [evidencia](evidencia_reloj_cruce.txt) conserva los conteos y los axiomas.
