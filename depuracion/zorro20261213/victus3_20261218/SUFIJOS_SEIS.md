# Cuánto aporta la serie de encuentros después de las cribas previas

18 de diciembre de 2026 · [Primer encuentro con seis](SEIS.md) · [Progresiones](RACHA_SEIS.md) · [Precios](PRECIOS.md) · [Cruce de sitios](CRUCE30.md)

## C · Población y cuentas

Para t entero ≥0, n=212383+589824t y T par x/2 e impar (3x+1)/2, prolongado después de 1, se mide la densidad natural entre los **t del padre**. Partir del [pendiente a 24 cifras](evidencia/combinado24.csv) en H=128,8192, D=6. Esa criba usa 24 cifras ternarias de t en el paso 16, 14 en el 30 y en cada fecha del 16 al H prueba los precios de inversas de hasta D impares **totales**. La nueva regla utiliza seis impares **más** que n. En h=45 el socio gasta 35 en total.

La tabla descuenta sólo los t aún sin certificado que pertenecen a la progresión de h=45 o a la unión de las progresiones de todas las fechas h≥45. La segunda columna de ganancias incluye la primera.

| H | Ganancia en 45 | Ganancia en la serie | Fracción retirada del pendiente | Nuevo pendiente sobre el padre |
|---:|---:|---:|---:|---:|
| 128 | 2,02822·10⁻¹⁴ | 1,11184·10⁻¹³ | 4,05343·10⁻¹⁰ | 0,000274296071905887482 |
| 8192 | 9,78093·10⁻¹³⁹ | 5,57197·10⁻¹³⁸ | 2,87202·10⁻¹⁰ | 1,94008804688382966·10⁻¹²⁸ |

Las cifras son aproximaciones. [Fracciones en 45](evidencia/sufijos6.csv), [serie completa](evidencia/serie6.csv) y [razones](evidencia/sufijos6.txt). La variación del pendiente está medida con las mismas cribas a cada H. Su tamaño no acota el primer t que podría quedar fuera de toda reunión.

## B · Separar las cifras de los bits

Todas las progresiones tienen t≡6974 mod 16384 y t≡54 mod 81. En esa rama binaria la máscara de centro a 14 cifras en 30 coincide con la de centro en 16. En 30 no hay visita certificada a ninguno de los lados con ese presupuesto. No queda una elección de lado que correlacione la decisión con los bits siguientes. Al restringir los pesos del filtro de 16 a 54 mod 81 quedan

    W=3367742802 de 3²⁴ restos de t.

El factor W/3²⁴ ya incluye el coste de la condición módulo 81. En las progresiones de la [racha](RACHA_SEIS.md), t=1825774398+81·2²⁶k, esto equivale a W de 3²⁰ clases de k. Las condiciones de salida eligen una clase de k módulo una potencia de 2. Son independientes de las ternarias en densidad por el teorema chino del resto.

Escribir f_H(h,w,c) para la cantidad de palabras de H−h bits que pasan los filtros de precios a partir de h inclusive desde peso w y resto c de Tʰn módulo 729. La progresión de fecha h fija una palabra hasta h. El peso es h−16. El resto se obtiene de

    c_h ≡ ((3/2)^(h−44) · (5601506796893237+1) − 1)/4 mod 729.

Se divide por inversos modulares. En las primeras cuatro fechas se tiene 380,479,263,668 y desde h=49 se obtiene 182 porque 3 divide el factor entre paréntesis que precede a la potencia. Para cada fecha hasta 128 el [control de las trayectorias](control/sufijos6.py) comprueba que el prefijo alcanza ese estado y pasa la criba D=6. Más allá de ese corte sólo quedan impares y al final dos pares. Durante la racha el precio crece por 3/2 y sale con precio 3^(h−16)/2^h, ya mayor que (3/2)⁶ para h≥128. Ése es el mayor precio posible con seis impares totales.

## A · Suma exacta y continuación infinita

Para h≤H cada una de las f_H(h,h−16,c_h) terminaciones tiene peso binario 2^(16−H). Para h>H los prefijos pasan todos los ensayos hasta H, incluso si el primer par ya cayó en H. Cada progresión aporta 2^(16−h). La suma de estas últimas es exactamente 2^(16−H). La cola con h por encima de un corte creciente está dentro de una sola clase binaria de densidad tendiente a cero, por la divisibilidad de Z(k)+1. Esto justifica sumar las densidades de la familia numerable. La ganancia es

    W · (1 + Σ_{h=45}^H f_H(h,h−16,c_h)) / (3²⁴ · 2^(H−16)).

Para la fecha 45 sola se reemplaza el paréntesis por f_H(45,29,380). La [transferencia en GMP](control/coeficientes.cpp) conserva la serie de estados y la tabla completa de 45. Un [segundo cálculo](control/sufijos6.py) retrocede de 45 a 30 en ambos horizontes y coteja todos los coeficientes de centro. Para H=128 rehace también la serie completa desde el final. Las tablas intermedias grandes se conservan por [huella](evidencia/sufijos6.sha256). Ejecutar `bash comprobar.sh sufijos6` con GMP.

Las trayectorias de la serie tienen socios menores por [prueba en Lean](lean/RelojSeis.lean). La medida y el descuento son una derivación escrita con conteos enteros. La [primera reunión libre de presupuesto](ANTERIOR_SEIS.md) requiere un análisis aparte.
