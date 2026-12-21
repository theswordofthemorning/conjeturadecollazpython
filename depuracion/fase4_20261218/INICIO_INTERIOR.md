# Leonas y Vicuñas · Aprovechar el peso al principio

[Los cuatro de Codex B](../../codexB/CodexBInicial/CodexBInicial.md) ·
[Antes](CATORCE_INTERNA.md) · [Dos recuentos](control/comprobarInterior.sh)

## F4-323. Los cuatro avisos y la lectura en 23

En \(x=r+589824t,\ t\ge0\), mantener el corte de 373 bits de t y
\(0\le b\le14\) tritos de t. Se sigue \(T(z)=z/2\) para par,
\((3z+1)/2\) para impar, aun después de 1. Cada retirada acredita
una reunión con algún positivo menor para cada origen, a fechas
libres. Se cuentan las casillas completas de cada padre.

Codex B detectó cuatro cruces con sus diez cabeceras iniciales,
un testigo de la izquierda y un producto de las columnas de 16 por
la supervivencia binaria. Se conserva [su prueba de las
visitas](../../codexB/CodexBInicial/CodexBAvisos.lean), comprobada
en [F4-321](evidencia/catorce/axiomas.txt). Aquí se mide el saldo
de las tres opciones en 23, cubriendo los 6795 de peso inicial
menor que 16, incluidos los cincuenta padres de esas cabeceras.
Entre \(23\le j<34\) se usa \(k=\min(w_j,a)\) con \(a=15,16\).
En los demás pasos se conserva F4-322. Los cinco de peso 16 aún
no se modifican.

| Padre | Antes | Producto de B | Corte en 23 y a=15 | Corte en 23 y a=16 |
|---:|---:|---:|---:|---:|
| 112731 | 100,714020075 | 99,614292641 | 99,613270375 | 99,499366499 |
| 288303 | 101,014407391 | 99,917368271 | 99,910310327 | 99,796058678 |
| 336039 | 101,065550796 | 99,963891445 | 99,961010117 | 99,846706764 |
| 503655 | 100,300741595 | 99,650868007 | 99,643988229 | 99,587707648 |

Son abiertas por mil millones, a 14 tritos y redondeadas a nueve
decimales. [Los 750 contrastes](evidencia/interior/avisos.csv)
incluyen el producto antes de escoger la mejor de las dos cotas
de B. Se comparan métodos completos. La parte ya retirada en 16
se conserva por el transporte de [F4-306](CASAS_TRITOS.md).

## F4-324. Dos cuentas grandes bastan

Fijar el resto de \(Z=T^j x\) y todas las demás condiciones salvo el
veto inicial del primer signo. Denotar por \(D,L,R\) las cantidades
de sufijos binarios que sobreviven sin veto, vetando 0 o vetando 1.
Un sufijo incluye las paridades hasta 388. En 389 hay una única
palabra vacía y se permite escoger cualquiera de sus ocho
prolongaciones del control de [F4-241](TRES_ESTADOS.md).

La primera colección es la unión de las otras dos. En efecto,
basta elegir un testigo de supervivencia. Si aparece el signo, el
veto del signo contrario sirve. Si el signo no aparece, se puede
añadir un veto compatible con los acumulados, pues los dos juntos
rechazan. Por tanto \(e=L+R-D\) es el tamaño de la intersección.
En la fecha terminal \(e\le1\). Antes de ella, en resto 1 se decide el
signo y \(e=0\). En resto 2, la rama par pasa a resto 1. Si quedan dos
o más lecturas, sólo la rama impar puede prolongar la intersección.
Si queda una lectura, cada hija aporta a lo sumo 1. Siempre \(e\le2\).

[DosCuentas](lean/DosCuentas.lean) comprueba en el núcleo la regla
local para cualquier combinación de rechazos, marca de altura y
nuevos vetos, el terminal, la cota por capas y la identidad de
reconstrucción \(D=L+R-e\). La cota de dos incluye todos los estados
intermedios. Esto permite guardar dos enteros grandes y un byte
por estado. La elección de las ocho prolongaciones y las tablas de
inversas son externas.

Con \(c_l,c_r,c_{lr}\) columnas que permiten 0, 1 o ambos, el saldo
se puede calcular como
\[
 R(c_l-c_{lr})+L(c_r-c_{lr})+D c_{lr}.
\]
Esta forma también vale para las **diferencias** de las cuentas
si se añade una puerta. Evita interpretar \(D-L\) como una ganancia
cuando se ha perdido sólo una opción de una continuación doble.
[Axiomas](evidencia/interior/axiomas.txt).

## F4-325. Los 6795

Al empezar en 23 las continuaciones activas llevan al menos
15 impares. Conocemos \(Z\bmod3^{w_j}\) por el prefijo y la
identidad de elevación. Los cuatro controles pueden usar esa
precisión hasta 16 y uno más en los dos destinos que multiplican
por 3. Las ventajas estrictas usan a lo sumo 17 impares inversos.
Conservan el margen de [F4-321](CATORCE_INTERNA.md). Al bajar a 10
en 34 se conserva el veto pendiente y sólo se reduce el resto.

Se responden 264903 y 267936 consultas respectivamente. Coinciden
la [recurrencia normalizada](control/consultaInicialA.cpp) y las
[palabras inversas físicas](control/consultaInicialB.cpp). Las 137
consultas posteriores a 68 se leen de la frontera ya verificada.
En cada caso [el repaso](control/repasarCasas.cpp) visita los 97344
prefijos vivos y cinco descuentos parciales. Quedan 72603 ternas de
listas. Las columnas se cuentan en ambos sentidos y
[la resta por prefijo](control/proyectarInterior.py) usa las claves
y columnas de la fecha anterior, incluyendo las ramas ahora vacías.
Las correcciones parciales no cambian. Coinciden las 102000 cuentas.

| Aumento | Prefijos que cambian | Se agotan | Pierden la opción doble | Padres que ganan en cada nivel |
|---|---:|---:|---:|---:|
| 10 a 15 | 18653 | 55 | 80 | 6795 |
| 15 a 16 | 5109 | 0 | 0 | 2395 |

En 12 y 13 tritos 176379 cruza al usar la cifra 16. Con 14 se
alcanza **6354 de 6800**. El peor sigue en 262143, con el saldo
de F4-322. [Cuentas a 15](evidencia/interior/union15.csv),
[a 16](evidencia/interior/union16.csv), [cruces](evidencia/interior/cruces.csv)
y [ganancias netas](evidencia/interior/balance.csv).

### Repetición

Desde fase 4 se dan el intercambio de F4-311, la salida de F4-322 y
una ruta nueva para guardar las dos tablas interiores. `saldo` verifica
las tablas ya generadas. Se conservan [huellas](evidencia/interior/huellas.sha256)
y [fuentes de B](evidencia/interior/fuentesB.sha256).

```bash
bash control/comprobarInterior.sh formal
bash control/comprobarInterior.sh datos 4 "$directorio" "$catorce" "$interior"
bash control/comprobarInterior.sh saldo 4 "$directorio" "$catorce" "$interior"
```
