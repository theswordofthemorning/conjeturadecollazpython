# Siete fórmulas que explican las incorporaciones de cuatro impares

18 de diciembre de 2026 · [Regla de redondeo](REDONDEO_CUATRO.md) · [Adelanto en 16](ADELANTO_IMPAR.md) · [Tabla de progresiones](evidencia/fichas4.csv) · [Recuentos](evidencia/cuatro.txt)

## C · Separar incorporaciones de totales

Para T en positivos, mitad en el par y (3x+1)/2 en el impar incluso tras 1, se estudian los 6800 padres n=a+589824t, t≥0 entero. Escribir Rᵈ(n,h) cuando un positivo menor llega a Tʰn con hasta d entradas impares más que n en sus h pasos. El reloj del visitante es libre. Las [reglas de redondeo](REDONDEO_CUATRO.md) dan el visitante de R⁴ cuando falla R² en los plazos de esta nota.

Para h=17,…,30 y t₀ de 0 a 2^(h−16)−1, una incorporación es un resto r módulo 9 de t tal que

    t ≡ t₀ mod 2^(h−16),   t ≡ r mod 9,
    R⁴(n,h),   no R⁴(n,h−1),   no R²(n,h).

Se verifican las condiciones en la progresión completa. Es una incorporación al pasar de un sitio al siguiente. En la comparación con otras cribas se descuentan las intersecciones. Resultan **4811 progresiones disjuntas en 262 padres**. Entre los padres con un resto ya admitido por R⁴ en 16, hay 45 incorporaciones. La primera de ellas ocurre en 248743 en el paso 26. En el conjunto completo las primeras dos ocurren en el paso 17 en 360447 y 567423. En 212383 no aparece ninguna y [Lean amplía esa exclusión al paso 116](lean/DesplazaCuatro.lean).

La cuenta terminal de 297316852 clases aún en pie en 30 y las 79 ramas binarias con dos restos coinciden con [Paso ternario](../PASO_TERNARIO.md). Se cotejan los resultados por resto del padre módulo 9 y las 34575106 ramas sin R², padre por padre. El resultado anterior daba los totales de 16, 19 y 30 bajo una condición de pendiente. Aquí se determinan las fechas intermedias y las fórmulas sin exigir de entrada una comparación de pendientes.

## B · Fórmulas y ejemplo que distingue al piloto

En cada progresión usar 81m=64n+C. Si n=81l+n₀, la columna m₀ indica m=64l+m₀. El valor d de la tabla es un sumando, y g un exponente, en T⁶m=3ᵍn+d. La reunión se comprueba en el corte de cada fila del CSV, T^(h+6)m=Tʰn. Una primera visita a 3ᵍn+d por sí sola puede no dar reunión en ese corte.

| C | n₀ | m₀ | g | d | Incorporaciones | Padres | Celdas tras R² a 30 y los tres sitios en 16 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| −225 | 63 | 47 | 1 | −7 | 9 | 3 | 7892576 |
| −169 | 52 | 39 | 1 | −4 | 216 | 34 | 225385344 |
| −81 | 0 | −1 | 2 | −1 | 3983 | 175 | 12256256734 |
| −33 | 60 | 47 | 1 | 2 | 14 | 2 | 0 |
| 15 | 39 | 31 | 1 | 4 | 544 | 34 | 804835239 |
| 111 | 78 | 63 | 2 | 26 | 5 | 2 | 2835088 |
| 143 | 37 | 31 | 1 | 10 | 40 | 13 | 28947359 |

En la fila con n₀=0 se toma l≥1. Los campos del CSV son a,b,r,h,t₀,e,m, con b=(C+45)/4 y e el representante común mínimo de t. El visitante de la tabla de progresiones es el de ese representante. Al aumentar t en 9·2^(h−16)v, con v natural, n aumenta en 81·2ʰv y el visitante en 2^(h+6)v.

### La rama que adquiere un segundo resto

En a=248743 tomar t=389+1024u. El origen es N(u)=229690279+603979776u. En **cada** fecha de 0 a 25, R⁴ se cumple exactamente si u≡6 mod 9. En 26, R³ falla para todos los u y R⁴ se cumple exactamente si u≡0 o 6 mod 9. El [contraste en Lean](lean/ContrasteCuatro.lean) certifica los extremos, la prolongación y la exclusión. En u=9v se obtiene

    n=229690279+5435817984v,    m=181483679+4294967296v,
    T²⁶ n = T³² m = 442001828+10460353203v,
    w(26,n)=17,               w(32,m)=21.

El visitante corresponde a U′=(16n+47)/9 en el paso 2. Si U=(16n−7)/9, entonces U′=U+6. En el piloto el mismo desplazamiento encuentra un sitio menor que el origen antes del paso 20 de U′. Si acabara llegando con el peso y el reloj del testigo, ya habría R². Esto impide trasladar la incorporación al piloto. Los cálculos en la rama de 248743 dejan 5 de 16 extensiones binarias hasta 30 y 401126 prolongaciones ternarias de su resto en las 14 cifras. Son 2005630 celdas tras el descuento especificado en el apartado siguiente.

## A · Cobertura sin contar dos veces

La unidad es la celda (a,t mod 2¹⁴,t mod 3¹⁴) con a fijo en la lista. Al extender hasta 14 bits y dos cifras ternarias, las 4811 incorporaciones dan 90738 celdas distintas de esa precisión corta. Quedan 40315 tras R² en 30. Para cada una se descuentan en 16 las visitas por el centro o por los dos lados con las 14 cifras ternarias de t, según [Tres sitios](../TRES_SITIOS.md). La suma de la última columna es 13326152340. La fila de C=−33 ya estaba incluida en el ensayo de los [dos destinos](../DOS_DESTINOS.md).

Así la unión del corte de Tres sitios y R⁴ en 30 pasa de 387008078783928 a **387021404936268 de 532876315852800** celdas, aproximadamente 72,62875 %. La contribución ya entra en R⁴ cuando se usa éste como base del recuento. Si se descuentan también en 30 las visitas a ambos lados sin cifras nuevas de t, el aporte es 13278229946. Se obtiene el mismo número con una cifra en 30. Los ensayos que deciden un lado por la cola binaria, los de mayor precisión en 30 o los de 8192 pasos no forman parte de esta comparación. Ningún padre se retira.

### Verificación

El [cálculo en C++](control/cuatro.cpp) comienza en h=16. En una rama t=t₀+2^(h−16)v el sitio es X+3^(w+2)v y el origen N+9·2ʰv. Se retrocede por todas las inversas con un presupuesto inicial de w+2 impares y h−w+2 pares. En cada nodo se mantienen el sitio Y+Bv, el número r de impares restantes y el de pares restantes. Si Y<N y B≤9·2ʰ ya se certifica R² para toda la rama. De otro modo se exige Y≥N y B≥9·2ʰ antes de continuar. Cada inversa impar dentro del presupuesto divide exactamente la pendiente duplicada por tres. Al agotar los pares con r>0 se comprueba directamente que la alternativa siguiente, una mitad leída al revés, da

    2^(r+2)(2Y+1)>3^(r+2)N,      2^(r+2)·2B≥3^(r+2)·9·2ʰ.

Esto la excluye incluso para R⁴ por la cota de [Fecha impar](FECHA_IMPAR.md). Al agotar los impares en una rama aún abierta, se exige que tampoco queden pares. Entonces B=2^(h+4). Se verifica 2Y−1≥3N y 8Y>9(N+1) y las desigualdades de pendientes. La primera descarta una sola inversión impar y la segunda descarta usar alguna mitad en las dos inversiones restantes, pues el menor valor con dos impares y una mitad es al menos (8Y−10)/9. Sólo quedan dos impares consecutivos. Se resuelve Y+Bv≡−1 mod 9 y se comprueban el orden físico en la base y las pendientes. La máscara de cada rama se compara con la de la fecha anterior en la misma coordenada t. Se omiten los descendientes con R² ya certificado.

Todas las operaciones se efectúan con enteros sin signo de 64 bits y los productos de la exclusión con 128. En el corte, X≤9·3ʷ+(3/2)ʷ por la suma de incrementos de una palabra, y B=3^(w+2). Hasta la exclusión sólo se duplica a lo sumo h−w+3 veces, ya que una inversión impar reduce ambas coordenadas. Con h≤30 los valores duplicados quedan bajo 2⁵⁵ y los productos con las potencias de dos y tres usados en la prueba caben en 128 bits. El cálculo comprueba los cruces de orden y detiene el programa si requieren subdivisión adicional.

El [segundo cálculo](control/cuatro.py) reconstruye todas las raíces de las incorporaciones por brechas, visita las progresiones hacia delante y elimina duplicados en la cuadrícula común. Para el descuento usa el cálculo de [núcleos](control/contraste30.py) en 16 y otra inversión en 30. Se verifica por padre la cantidad admitida por el filtro de 16 contra la tabla histórica. Las [huellas](evidencia/cuatro_sha.txt) permiten cotejar las tablas intermedias completas.

El comando `bash comprobar.sh cuatro` incluye los dos cálculos, los [certificados generados](control/fichas_cuatro.py), [AltasCuatro](lean/AltasCuatro.lean) y las [listas de axiomas](evidencia/axiomas_cuatro.txt). Altas.testigos certifica la fórmula, el orden, la progresión, la igualdad y los pesos de cada una de las 4811 filas para todo v. El carácter exhaustivo del censo y el descuento de las cribas son cálculos externos. En la rama detallada de 248743 y en el piloto se han verificado también exclusiones universales en Lean.
