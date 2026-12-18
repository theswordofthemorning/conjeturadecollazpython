# El primer aporte de seis impares adicionales en el padre de 212383

18 de diciembre de 2026 · [Cuatro](REDONDEO_CUATRO.md) · [Informe](INFORME.md) · [Dos recorridos](evidencia/seis.txt) · [Lean](evidencia/axiomas_seis.txt)

## C · El cambio de fecha

En positivos T divide al par por dos y transforma al impar x en (3x+1)/2, incluso después de llegar a 1. Escribir w(h,n) para el número de entradas impares en las h salidas de T desde n. Para h≥0 se pregunta si

    Rᵈ(n,h) ⇔ ∃ m,j, 0<m<n, j≥0, Tʲm=Tʰn, w(j,m)≤w(h,n)+d.

Se permiten fechas distintas y no se impone un límite previo a j. El exponente d es un **exceso**. En la [criba de precios](PRECIOS.md) D es el número **total** de impares de la ruta inversa, que da otro ensayo.

Tomar n=P(t)=212383+589824t, t entero ≥0. Poner

    V(t) ⇔ t≡4 mod 9 o t≡3,52 mod 81,
    A(v) = 1825774398 + 43486543872 v,    v entero ≥0.

**Para todo t y todo 0≤h≤45 se tiene**

    R⁶(P(t),h) ⇔ R²(P(t),h) o V(t) o (h=45 y t=A(v) para algún v).

Los once restos de V entre 81 ya sirven a la fecha cero. Para t=A(v) hay R⁶ en 45, carece de R⁶ en 0…44 y carece de R⁴ en 45. El socio se calcula sin recorrer el árbol,

    n = 1076885558738335 + 2^45·729 v,
    m = (512n−1241)/729 = 756331146877951 + 2^54 v,
    T⁴⁵n = T⁵⁴m = 2100565048834964 + 3^35 v,    pesos 29 y 35.

[PrimeraSeis](lean/PrimeraSeis.lean) contiene los enunciados completos. El resultado es sobre todos los miembros del padre en ese intervalo de fechas. No decide por qué ruta se reúnen los demás miembros a fechas posteriores.

## B · Del visitante elegido a dos posibilidades

Para h≥16, suponer que no hay R² ni V. Por [cuatro impares](REDONDEO_CUATRO.md) tampoco hay R⁴. Si hay R⁶, tomar el último sitio m menor que n en una trayectoria que dé esa visita. Debe ser impar. Su salida u=(3m+1)/2 satisface n≤u<3n/2 y desde ella hasta el encuentro todos los sitios son ≥n. Lo mismo se cumple desde n. Poner w=w(h,n). Desde u el peso es w+δ para δ=4 o 5 por exclusión de R⁴.

En [DesplazaSeis](lean/DesplazaSeis.lean) se comparan las dos rutas con la desigualdad (2) de Cuatro. Si j es el reloj de u, al coincidir los sitios resulta

    3^δ u ≤ 2^(j−h)(n+w),    2^(j−h)n ≤ 3^δ(u+w+δ).

Como 100(w+6)≤n, para δ=4 la potencia de dos estaría estrictamente entre 64 y 128. Para δ=5 está entre 128 y 512. Queda j=h+8 y peso w+5. El socio m llega en h+9.

Usar la coordenada x+1 de [CuentaPares](lean/CuentaPares.lean). Sea D(x,l) la suma de 2ⁱ/3^w(i,x) justo antes de cada salida par entre 0 y l−1. Para todo prefijo i del origen vale 100·2ⁱ≤101·3^w(i,n) y para uno del recorrido de u vale 100·243·2ⁱ≤101·256·3^w(i,u). Son las cotas por comparación de la cola hasta el encuentro. Aplicarlas justo **después** de cada par da

    D(n,h) ≤ 0,505 e,    243 D(u,h+8) ≤ 129,28 (e+3),    e=h−w≤16.

La última cota se obtiene del precio al final y h≤45. La igualdad 256(n+1+D(n,h))=243(u+1+D(u,h+8)) implica

    −5200 ≤ 729m−512n ≤ 4000.

Fijar t=r+81k, 0≤r<81. La banda entera para m se desplaza exactamente en 2²⁵k. La paridad y los pesos hasta 25 se conservan. Fuera de V hay 442 candidatos impares en esas bandas. La prueba de los precios hasta el paso 24 de u deja sólo

| r | m para k=0 | 729m−512n | T²⁵m para k=0 | peso |
|---:|---:|---:|---:|---:|
| 54 | 22518783 | −1241 | 7020069200 | 21 |
| 80 | 33289343 | −89 | 1153079347 | 19 |

En 80, el positivo menor 39992319+2¹¹·3⁹k llega al mismo T²⁵m en 11 pasos con diez impares. Al seguir la cola aporta R². [PilotoSeis](lean/PilotoSeis.lean) prueba la selección y el descuento.

## A · Cómo se reduce un árbol de 2²⁹ continuaciones

Para el resto 54 se alinean los sitios

    X=T¹⁶n=86667527+3^17 k,    Z=T²⁵m=81X−487=7020069200+3^21 k.

Asignar pesos iniciales 11 y 15, respectivamente. Al segundo se le quitaron los seis impares de ventaja para que la meta sea coincidir en sitio y peso. A la fecha alineada i, 16≤i≤H=45, denotar por v el peso acumulado de una rama y por x su sitio. En ambas ramas se exige 100·2ⁱ≤101·3ᵛ. Al definir

    U(i,v,x)=2ⁱ 3^(H−v) x

un paso par deja U intacto. El impar añade 2ⁱ 3^(H−1−v), y cada v sólo puede cobrarse una vez. Por tanto U en el encuentro pertenece al intervalo cerrado [U,U+C(v)] con

    C(v)=Σ_{s=v}^{H−1} 2^b(s) 3^(H−1−s),
    b(s)=max { l≤H−1 : 100·2ˡ≤101·3ˢ }.

[Deriva](lean/Deriva.lean) prueba la desigualdad por inducción. Basta cotejar las diferencias consecutivas de C. En cada nodo queda un parámetro libre a. Aumentarlo en uno aumenta cada sitio en 3^(v+6), por tanto ambos extremos de ambos intervalos suben en la misma cantidad 2ⁱ3^(H+6). Al elegir la paridad de a se divide el árbol en dos hijos de la misma forma. [Intersección](lean/Interseccion.lean) elimina de una vez un nodo si los intervalos no se tocan, si un prefijo no cumple el precio o si la diferencia de pesos supera H−i.

El [certificado de colisión](lean/ColisionSeis.lean) admite sólo dos hojas, ambas en i=45, con t módulo 81·2²⁹ igual a 1825774398 o 23506265502. En la segunda, el menor 11857824056625223+2²¹·3²¹v llega en 21 pasos con 14 impares. Eso da R². En la primera, [la inversión completa](lean/PrimeraSeis.lean) hasta 31 impares excluye R². El teorema de cuatro excluye R⁴. La [apertura de seis](lean/DesplazaSeis.lean) excluye un primer éxito con cinco bajo las mismas condiciones. Para h<16 se prolonga cualquier éxito a 16, donde R² implica t≡4 módulo 9. Cada caso de V se certifica con un visitante directo a n y se conserva hasta h.

### Contraste independiente

[El programa en Python](control/seis.py) rehace el corte por U en 2639 nodos contando también los descartes. Un segundo procedimiento toma x+1 y calcula el incremento mínimo y máximo después de cada prefijo condicionado a cada posible peso **final común**. Se admiten todas las palabras que respetan el precio. Para reunir antes de H basta poder añadir salidas impares simultáneas hasta H en este cálculo abstracto. Mantienen la igualdad y el precio, sin requerir que sean las paridades físicas posteriores. El segundo árbol tiene 653 nodos y llega a las mismas dos hojas. Se coteja con `bash comprobar.sh seis`.

Las palabras admitidas son una condición necesaria hasta que se comprueban las identidades enteras de los testigos. La [aportación después de la criba a 8192](SUFIJOS_SEIS.md) requiere otro descuento. Los 6800 padres siguen pendientes.
