# Leonas y Vicuñas · Cinco restos para todas las cabeceras

[Visitas por columnas](CORTE_TERNARIO.md) · [Unión anterior](SALDO_MINIMOS.md) · [Piloto de Codex B](../../codexB/CodexBTransportes/CodexBTransportes.md)

Para \(x=r+589824t,\ t\ge0\), usar \(T(z)=z/2\) en par y
\((3z+1)/2\) en impar, incluso después de 1. En cada paso \(J\),
\(Z=T^Jx\) y \(W=w_J\) cuenta entradas impares. Los socios se
buscan para **ese mismo** \(x\), con dos fechas libres. Por padre
contamos casillas de \(t\) módulo \(2^{373}3^b,\ 0\le b\le14\).
Basta una visita de algún \(0<y<x\) para cada miembro. El socio
puede depender del miembro.

## F4-303. ¿La primera separación de Codex B gana algo?

En la cabecera \(54383\bmod 65536\), Codex B ha encontrado
\[
 x=9426031+75497472q,\quad t=15+128q,\quad r=578671,
 \qquad y=8378695+67108864q=(8x+7)/9 .
\]
Se tiene \(T^{23}x=T^{26}y,\ (w_{23}(x),w_{26}(y))=(15,17)\).
La palabra del visitante consume nueve pares. B prueba que hasta el
octavo par esa visita directa no existe y que en los otros cuatro
padres del mismo prefijo binario tampoco hay pase directo hasta 23
con dos tritos. Se reprodujeron en copia temporal
[el transporte](../../codexB/CodexBTransportes/CodexBTransporte.lean)
y [la separación](../../codexB/CodexBTransportes/CodexBSeparacion.lean).

Para medir el saldo, el bit 16 es 0 y el sitio 17 tiene resto 1 y
bit 1. Así el signo a partir de 16 es 1. En el prefijo
\(a=x\bmod 2^{23}=1037423\) quedan
\[
 N=728466963328207854633948413579524319148284144262851588308821313592702719832945201788936025446272372708
\]
continuaciones binarias antes del cruce con los destinos en 16,
descontadas las anteriores retiradas binarias. No hay visita mixta
reservada que descontar en ese padre. En 16 sobreviven al signo 1
exactamente una columna para \(b=0\) y 4490836 para \(b=14\). En 23
no sobrevive ninguna por el testigo de B. **Se ganan \(N\) casillas
binarias y \(4490836N\) mixtas** sólo por ese prefijo en 578671.

[Piloto completo](evidencia/casas/piloto.csv), en unidades de \(N\).
Los otros cuatro beneficios con 14 tritos corresponden a usar también
las columnas más finas. En los cinco casos la prohibición de 0 está
activa en 23.

Padre | Binario | Con 14 tritos
---:|---:|---:
119919 | 0 | 66959
185455 | 0 | 263503
316527 | 0 | 258855
513135 | 0 | 77797
578671 | 1 | 4490836

## F4-304. Pasar de 16 a 23 en todas las demás cabeceras

Los cinco padres con \(w_{16}=16\) conservan el cálculo en 34 de
[F4-255](CORTE_TERNARIO.md) y [el vecino](PESO_VECINO.md).
En las otras 1359 cabeceras aplicar en 23 los tres destinos de
[F4-236](UN_SIGNO.md) con sus pesos efectivos
\[
  (D,W)=(Z,W),\qquad (L,W-1)=(\lfloor Z/3\rfloor,W-1),\qquad
  (R,W+1)=(3Z+(Z\bmod3),W+1).
\]
Se mantienen los avisos y toda la prueba de [F4-241](TRES_ESTADOS.md).
La persistencia de F4-253 usa únicamente el resto no nulo y la regla
del signo, así que vale en todas las cabeceras. Si se consume el signo
elegido, el visitante de ese lado pasa a D. En otro caso el visitante
sigue en su lado. Así se conserva toda visita de 16 al pasar a 23.
Para una visita directa anterior a 16 se compone con los pasos del
origen hasta 16 y luego hasta 23. En ambos relojes aumenta el peso
por igual.

Una precaución con las cabeceras pequeñas es elegir el primer
representante \(X\ge2^{30}\) de cada resto módulo \(2^J\).
Por [F4-224](GIRO_MINIMO.md) todo superviviente tiene \(t\ge2036\)
y \(589824\cdot2036>2^{30}\). Ningún miembro pendiente queda debajo
de \(X\). Se comprueba en cada palabra activa
\(3^{w_i}>2^i\) para \(1\le i\le J\).

Al invertir un destino \(V\) de peso efectivo \(v\), parar en un
pase de precio admisible o al consumir \(v\) impares. En el segundo
caso quedan semillas \(2^e x+h\) con \(0\le e\le9\) por
[F4-254](CORTE_TERNARIO.md). Se verifican la inversión por pasos y
el avance por bandas para **cada prefijo** antes de identificar
listas iguales.

Fecha | Prefijos activos | Ternas distintas | Semillas distintas | Uniones distintas
---:|---:|---:|---:|---:
16 | 1359 | 1178 | 1226 | 1645
23 | 97399 | 72652 | 2315 | 103815

[Dos recorridos](control/firmasCasas.cpp) · [Banda de avance](control/bandasCorte.cpp) · [Huellas](evidencia/casas/huellas.sha256)

## F4-305. Cuándo se puede trasladar una cuenta

Para \(J\le688,\ 999(J+2)<3x\) y prefijos altos hasta \(J\),
**todo pase** de los tres destinos a precisión \(u\le16\) da una
visita desde un positivo menor. En efecto por las cotas de
[BandaSemilla](lean/BandaSemilla.lean)
\[
       3^v(3x-6)\le 3\cdot2^J V\le 3^v(3x+W+2).
\]
Luego \(V>0\). Para \(T^dy=V,\ p=w_d(y)\le v+u\) el precio
\(\lambda=2^{d-J}3^{v-p}\) no supera 1. En igualdad se exige
\(y<x\). En caso estricto \(\lambda\le999/1000\) por
[F4-301](FECHA_DOBLE.md) para \(p\le v\). Si \(p>v\), o bien
\(d<J\), o \(2^{d-J}<3^{p-v}\) con \(p-v\le16,\ d-J<26\) y se
comprueban directamente las potencias. De \(3^p y\le2^d V\)
resulta \(3y\le\lambda(3x+W+2)<3x\).

Al ampliar una semilla con \(p'\le2+b\) impares todo el test de
integralidad depende de \(2^e x+h\bmod3^{p'}\). El signo y la
legalidad de los bits de la cabecera se determinan por separado.
Si los padres de dos cabeceras son \(r\) y \(r+9h'\), una vez
fijada **la misma lista** basta traducir el parámetro del segundo
al del primero por
\[
 t\longmapsto t+2414182h'\pmod{3^b},\quad
             65536\cdot2414182=1+33079\cdot3^{14}.
\]
La traslación es biyectiva para todo \(b\), incluido cero. No hay
que trasladar la coordenada binaria. El teorema chino del resto
reúne las dos coordenadas al final. En cada cabecera hay un padre
de cada resto \(0,1,3,6,7\bmod9\). Por tanto se pueden reutilizar
los **totales** de cinco cálculos por lista. Para un descuento ya
condicionado por tritos se usa la columna del padre efectivo.

[Lean](lean/CasasTritos.lean) comprueba el orden, la existencia de la
visita a partir de un pase y el cambio de coordenada con inversa.
El recuento y la traducción de la lista de semillas a las columnas
son externos. [Axiomas y módulos reproducidos](evidencia/casas/axiomas.txt).


## F4-306. Devolver los prefijos a la cabecera

Se toma la anticadena de las retiradas binarias de F4-252,
F4-259 y F4-281 junto con los pares en 34. Cada prefijo sobreviviente
tiene tres cuentas, donde el signo se busca desde la propia fecha \(J\).

* \(B\) cuenta las continuaciones permitidas antes de los tres pases.
* \(B_L\) añade una prohibición de 0, y \(B_R\) una de 1.
* Sólo admiten 0, sólo admiten 1 o admiten ambos, respectivamente,
  \(B-B_L,\ B-B_R,\ B_L+B_R-B\) continuaciones. En la tercera clase
  basta que una de las dos posibilidades sobreviva. Los bits fijos
  se detienen en 389 y se aplica la prueba final de F4-241.

Con \(C_L,C_R,C_{LR}\) los tamaños de las columnas sin D ni L,
sin D ni R y sin ninguno de los tres pases, el número abierto es
\[
 (B-B_L)C_L+(B-B_R)C_R+(B_L+B_R-B)(C_L+C_R-C_{LR})
 =B_R C_L+B_L C_R-(B_L+B_R-B)C_{LR}.
\]
En [A](control/prefijosCasas.py) se calcula el signo a partir de
\(J\) antes de restar un prefijo más fino. Si no ha aparecido se
añade el veto al final. En [B](control/repasarCasas.cpp) se recorren
en paralelo las tres rutas desde el instante \(J\) con los vetos
ya incorporados. Ambos usan la frontera de 68 de F4-252, con
[dos lecturas](control/consulta68.cpp) y las antiguas consultas
posteriores. Se cotejaron todos los enteros de las tres cuentas.

Entre las 24 visitas con tritos fijados, en 16 hay
[siete descuentos potenciales](evidencia/casas/mixtas16.csv) y en
23 quedan [cinco](evidencia/casas/mixtas.csv). Para cada uno se fijan
los tritos respectivos, se resuelven las dos congruencias y se evalúa
la [ventana de visita](INTERVALO_VISITA.md) frente a la inversión
directa. Se descuenta la contribución que sigue abierta, después de
las retiradas binarias y los tres destinos. Al comparar
[16](evidencia/casas/ajustes16.csv) y [23](evidencia/casas/ajustes.csv)
sólo cambian [ocho términos](evidencia/casas/solapes.csv), cinco
en 361887 y tres en 485487.

[Proyección independiente](control/proyectarCasas.py). Si el primer
signo entre 16 y 22 ya existe, se acredita a ese signo toda la masa
binaria del prefijo. En otro caso se conservan las tres cantidades.
Se recuperan exactamente los tres valores en cada una de las
1359 cabeceras. Después, para cada prefijo se vuelve a usar la
[tabla anterior](control/contarRamas.cpp) del padre, se comprueba
que ninguno de los tres términos gana columnas abiertas y se suman
las diferencias. El saldo tras los ocho ajustes coincide en las
102000 entradas con el [producto por ternas](control/saldoCasas.py).

## F4-307. Saldo con los mismos 373 bits

[Unión de los quince niveles](evidencia/casas/union.csv). La ganancia
se mide frente a F4-282. La media da a cada padre peso \(1/6800\).
Los porcentajes de la tabla están truncados hacia abajo.

Nivel | Padres que ganan | Peor padre | Cobertura mínima (%) | Media (%) | Superan 99,99999 %
---|---:|---:|---:|---:|---:
Binario | 260 | 65535 | 99,999952719724 | 99,999995688914 | 6340
14 tritos | 6795 | 262143 | 99,999955582107 | 99,999996200172 | 6349

El peor padre se conserva porque los cinco de peso 16 mantienen su
prueba anterior. El primer hueco por padre y nivel tampoco cambia.
Todo lo nuevo es un cierre por los tres pases en una fecha anterior
a 389 con la misma precisión, y el primer hueco de F4-282 resiste
incluso todo árbol binario finito. La meta de la peor garantía
permanece abierta.

### Repetición desde la frontera certificada por dos programas

Usar un directorio de F4-282 con `detalleNuevas` y la tabla de
consultas `respuestaPA` de [F4-252](CORTE_TERNARIO.md). Se cotejan
las huellas antes de usarlas. El modo formal lee sólo dos fuentes
de B y trabaja sobre copias temporales.

```bash
bash control/comprobarCasas.sh formal
F4_CASAS=1 bash control/comprobarCasas.sh datos 4 "$directorio" "$respuestaPA"
```

La variable opcional `F4_CASAS` conserva `detalleCasas` en el directorio.
No se reconstruyen las largas tablas de 389 a 68.
