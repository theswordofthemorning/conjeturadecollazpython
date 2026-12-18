# Un mismo socio óptimo para cualquier fecha desde 45 en el piloto

18 de diciembre de 2026 · [Primera clase en 45](SEIS.md) · [Sin límite de impares](ANTERIOR_SEIS.md) · [Ganancia después de las cribas](SUFIJOS_SEIS.md)

## C · Una identidad en infinitas progresiones

Para enteros positivos T divide al par por 2 y lleva al impar x a (3x+1)/2. Se continúa después de 1. En las j salidas desde x se cuentan w(j,x) entradas impares. Rᵈ(n,h) pide 0<m<n y j≥0 tales que Tʲm=Tʰn y w(j,m)≤w(h,n)+d. Fijar

    t(k) = 1825774398 + 81·2²⁶ k,   k entero ≥0,
    n = 212383 + 589824 t(k) = 1076885558738335 + A k,   A = 729·2⁴²,
    M = 756331146877951 + 2⁵¹ k,   729M + 1241 = 512n.

**Para todo h≥45 existe una progresión completa de t módulo 81·2^(h−16) en la que la primera fecha con R⁶ es h.** En h falla R⁵ y el socio M satisface

    0<M<n,   T^(h+9) M = Tʰ n,   w(h+9,M)=w(h,n)+6.

En ese sitio M es a la vez el único socio menor con tiempo mínimo y el único con mínimo de impares. Toda otra pareja de origen menor y reloj tiene ambas cantidades estrictamente mayores. En cada fecha anterior a h, Rᵈ con 0≤d≤11 se cumple exactamente cuando d=11 y k≡99 mod 243. Un socio con mayor gasto podría llegar a otro sitio antes. La [densidad de primeras fechas con reloj libre](ANTERIOR_SEIS.md) mide esa diferencia.

Ejemplos de los primeros representantes. La tabla completa del [control](evidencia/racha6.txt) conserva también los valores comunes.

| h | t | n | M | reloj de M |
|---:|---:|---:|---:|---:|
| 45 | 1825774398 | 1076885558738335 | 756331146877951 | 54 |
| 46 | 77927226174 | 45963348251065759 | 32281528538471423 | 55 |
| 47 | 99670498110 | 58788051877445023 | 41288727793212415 | 56 |
| 48 | 56183954238 | 33138644624686495 | 23274329283730431 | 57 |

## B · De dónde sale cada progresión

En el paso 42 para n y 51 para M se obtienen por [alzamiento](lean/RelojSeis.lean)

    X = 5601506796893237 + 3³⁴ k = 3Z+2,    w(42,n)=28,
    Z = 1867168932297745 + 3³³ k,            w(51,M)=33.

Fijar l=h−44≥1. Elegir k en la única clase módulo 2^(l+2) dada por

    k ≡ (2ˡ b − 1867168932297746) · (3³³)⁻¹,   b=3 para l par y b=1 para l impar.

Entonces z=(3/2)ˡ(Z+1)−1≡2 mod 4. [BandaImpar](lean/BandaImpar.lean) prueba que la identidad entera obliga a l salidas impares y construye la clase sin utilizar inversos modulares. Las dos rutas conservan X_l=3z+2. Si z=4u+2, las dos salidas siguientes son

    X_l = 12u+8 → 6u+4 → 3u+2,
      z =  4u+2 → 2u+1 → 3u+2.

Los pesos finales son 28+l y 34+l. Las clases son disjuntas porque la valoración en dos de Z+1 es exactamente l. Su unión tiene densidad natural 1/(81·2²⁸) en t. La suma geométrica es legítima porque la cola l≥L exige una sola clase de k módulo 2ᴸ. Aunque hay un certificado para cada fecha h≥45, la unión sólo cubre una parte del padre.

## A · Excluir a todos los visitantes de menor coste

Sea Y uno de X,Z y e un cupo antes de la racha. Para invertir desde Y_l se guarda el número s de impares de la racha aún sin retirar, el número r de pares ya retirados y un entero w con 0≤w<2ʳ. En un sitio intermedio y vale

    2ˢ(y+1+w) = 3ˢ 2ʳ(Y+1).

Al principio (s,r,w)=(l,0,0). Una inversión par lleva a (s,r+1,2w+1). Para invertir un impar con s positivo hace falta 3|w y se pasa a (s−1,r,2w/3). La repetición en w=0 cuesta un paso del visitante, de modo que induce una prueba para todo l. Mientras r,s estén definidos, y≥Y≥n. Si r alcanza R con 2^(R+e)Y≥3ᵉn, la desigualdad estricta 2ˢ(y+1)>3ˢ2ʳY excluye toda visita desde m<n con a lo sumo e+s impares. En efecto 2ᵇ(Tʲm+1)≤3ᵇ(m+1) cuando w(j,m)≤b.

Al llegar a s=0 queda el sitio afín 2ʳ(Y+1)−(w+1). Se invierte sobre el k libre comparando tanto el representante inicial como su pendiente. [RachaInversa](lean/RachaInversa.lean) verifica las reglas y [DosSitiosSeis](lean/DosSitiosSeis.lean) cierra los dos árboles con (Y,e,R)=(X,34,18) y (Z,32,18). Por tanto X_l exige más de 34+l impares y z exige más de 32+l.

Como l≥1, z≡2 mod 3. Las dos mitades 6u+4 y 2u+1 son 1 mod 3 y no menores que n. Sólo reciben un último paso par. Se obtiene así la exclusión para 6u+4 hasta 34+l impares y para 3u+2 hasta 33+l. Una reunión previa se prolonga al siguiente sitio sin alterar la diferencia de pesos. Eso excluye todo R⁶ anterior a h. [Teorema de todas las fechas](lean/RelojSeis.lean).

### Unicidad de los dos mínimos

Al permitir 33 impares en Z aparece únicamente el camino desde M a tiempo 51. Su inversa par inicial ya daría 2M≥n. Durante la racha, apartarse del camino impar requiere empezar por dos inversiones pares consecutivas, porque el primer doble es 1 módulo 3. [UnicaSeis](lean/UnicaSeis.lean) excluye ese subárbol desde (r,w)=(2,3) con R=19. La ruta por z es así la única posible hasta 34+l impares en el sitio común.

Si un visitante gastase al menos 35+l impares en j≤53+l pasos, de 3^w m≤2ʲTʲm se deduciría 3³⁵m≤2⁵³(Z+1), luego Tm<n. Acortando el reloj en uno, la inducción vuelve a dar la misma imposibilidad. [OptimaSeis.simultaneos](lean/OptimaSeis.lean) reúne la construcción y ambos mínimos.

### Primer adelanto de la fecha

Se vuelve a invertir X_l con (e,R)=(39,21). Esta vez importa no abrir la base antes de retirar el impar que aún falta después de un desvío por pares. [DesvioImpar](lean/DesvioImpar.lean) conserva esa condición. [OnceSeis](lean/OnceSeis.lean) descarta todos los desvíos y deja k≡99 mod 243 en la rama directa con exactamente 39+l impares. Para k=99+243v el menor

    m'=235651173875060415 + 2⁵⁹ v

llega al propio n en 17 salidas con 11 impares. Para la necesidad se prolonga cualquier visita anterior a la penúltima fecha y se deshace su último par obligatorio. [AntesSeis.anteriores](lean/AntesSeis.lean) certifica la equivalencia en todas las fechas 0,…,h−1 y para cada d≤11.

### Controles

Ejecutar `bash comprobar.sh racha6`. [Lean y axiomas](evidencia/axiomas_racha6.txt). El [contraste independiente](control/racha6.py) recorre las magnitudes negativas hacia delante hasta su primera llegada a 1 y agrupa los pares entre dos inversiones impares. Para r<R sólo hay que examinar los impares z≤2^(R−1). Cada inversión impar legal fuera de 1 reduce la magnitud por un factor a lo sumo 3/4, de manera que 3R impares ya la dejarían bajo 1. Quedan 489 raíces contando la directa para R=18 y 740 para R=19. Los tres controles inversos encuentran 0,0,1 soluciones respectivamente. Se ensayan además tres representantes por fecha de 45 a 172 y trayectorias hasta 1024 y 8192 como controles finitos.
