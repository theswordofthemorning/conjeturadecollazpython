# El salón de Omar y los tres fantasmas

[Explorar los dos recorridos con sus relojes](SALON.html) · [Después de K](SALON_LARGO.md) · [Volver a la lectura de Banthia](LECTURA.md)

Omar propuso mirar desde la primera canción tanto a quienes se sientan
pronto como a los rezagados. Hay tres horas que el cantinero debe anotar
por separado. Un número puede bajar de su valor inicial, encontrar una
uve con su vecino y llegar a 1 en momentos muy distintos. Los dos
participantes de la uve pueden pisarla con relojes diferentes.

## Un caso en que se ven las tres horas

Se usa \(T(x)=x/2\) para par y \(T(x)=(3x+1)/2\) para impar.
El índice 0 es la entrada. Tomar
\(t=\lfloor(\sqrt{19}-3)2^{8192}\rfloor\),
\(n=212383+589824t\), \(A=n-1\), \(B=n\).
Ambos tienen 2.472 cifras decimales, 8.212 binarias. Al corte
\(K=\lfloor\log_2 A\rfloor=8211\) se obtiene lo siguiente.

| Magnitud | A | B |
|---|---:|---:|
| Primera bajada bajo su propio origen | 1 | 21 |
| Impares en las primeras K entradas | 4.115 | 4.016 |
| Cifras binarias del valor tras K pasos | 6.523 | 6.366 |
| Tramos mínimos para cubrir K con los tres ciclos negativos | 2.032 | 2.038 |
| Copia ininterrumpida más larga dentro de K | 15 | 21 |
| Paso anterior a la primera uve, con su valor | 39.709 → 5 | 39.303 → 16 |
| Primera uve con relojes libres, en 8 | 39.710 | 39.304 |
| Primera llegada a 1 | 39.713 | 39.307 |

En el corte, \(T^K A>3^{98} T^K B\). Para excluir una uve anterior
basta observar que ninguna órbita puede contener a la vez a 5 y a 16.
El siguiente paso de cualquiera de ellos es 8 y después sólo se ven
4, 2 y 1. Una cita anterior desde cualquiera de los dos lados pondría
ambos valores en la misma órbita. Esta prueba excluye **todos** los
pares de relojes anteriores, sin tantearlos uno a uno.

Lean verifica la definición entera de \(t\) por dos cuadrados consecutivos,
las fechas, los dos testigos de copia en \(i=7222,g=41\) e \(i=5209,g=5\)
y la inexistencia de una copia más larga en cada prefijo. Los cálculos
concretos se comprueban en el núcleo.

- [DosMilCifras](lean/DosMilCifras.lean) y [CosteDosMil](lean/CosteDosMil.lean).
- [LargosDosMil](lean/LargosDosMil.lean) y [MaximasDosMil](lean/MaximasDosMil.lean).
- [EncuentroDosMil](lean/EncuentroDosMil.lean), en especial `primera` y `llegadas`.

Es un caso elegido por el desnivel al corte. La selección se declara
al final. La garantía para todas las parejas de una muestra se formula
por separado abajo.

## Qué se cobra en una imitación

Los fantasmas son las fases \(-g\) de los tres ciclos negativos conocidos
por el laboratorio. En valor absoluto forman el conjunto
\(G=\{1,5,7,10,17,25,37,55,82,41,61,91,136,68,34\}\).
Una copia de \(d\) canciones desde la entrada \(i\) de \(x>0\)
exige las mismas \(d\) paridades que una fase de ese conjunto.
La longitud desde esa fase es exactamente \(v_2(T^i x+g)\).
Cuando las paridades coinciden, la suma de las magnitudes se divide
por dos y en el caso impar se multiplica además por tres.
El primer desacuerdo consume el último factor dos.
En una ventana se trunca la copia en el extremo derecho.

En el piloto **para todo** \(t\ge0\) se tiene

\[
T^3 B+5=2^{12}(175+486t),\qquad
T^7 A+1=2^8(525+1458t).
\]

Los dos paréntesis son impares. Ambas copias se quiebran en el índice 15.
Tampoco otra fase desde esos mismos comienzos permite alargarlas.
Véanse [BailesFijos](lean/BailesFijos.lean) y [QuinceFases](lean/QuinceFases.lean).

Una copia larga, la proporción de comienzos, la unión de los pasos
cubiertos y el coste mínimo de cubrir todo son mediciones distintas.
Ni siquiera hay una separación exclusiva entre «imita» y «camina
como moneda». Un segmento con frecuencias normales contiene muchas
imitaciones cortas. Para \(d\ge6\) las quince fases dan residuos
diferentes módulo \(2^d\), de modo que la fracción exacta de comienzos
en un período es \(15/2^d\).

## Tramos elegidos después de mirar

Fijar \(m\ge1\), \(w\) impar positivo, \(c\ge0\), y observar
\(k=\lfloor\log_2 x\rfloor\mathbin{\rm div}m\) entradas de \(c+wx\).
«Salvo peso finito» significa excluir un conjunto \(E\) de parámetros
positivos con \(\sum_{x\in E}1/x<\infty\). El conjunto puede depender
de los parámetros **fijos**. Para una lista finita se unen las excepciones.

Para cualquier propiedad de \(d>0\) paridades consecutivas, y
\(0<\varepsilon\le2\) fijos, salvo peso finito la frecuencia de los
\(k-d+1\) comienzos posibles difiere en menos de \(\varepsilon\) de
la fracción exacta en \(2^d\) palabras. Se separan los índices según su
resto módulo \(d\) para que cada grupo lea bloques disjuntos. En un
período completo hay factorización del momento exponencial para los
bloques de cada grupo. La cota exponencial se suma primero por grupos
y luego en intervalos diádicos. Se permite que las ramas compartan bits.

Elegir ahora **cualquier** colección de \(R\) tramos de copia enteramente
dentro del prefijo, con solapes, huecos y fases a voluntad. Si \(d\ge6\),
el número \(U\) de posiciones distintas cubiertas satisface

\[
 U < k(15/2^d+\varepsilon)+(d-1)R .
\]

En efecto, cada posición cubierta da un comienzo de longitud \(d\)
o cae entre las últimas \(d-1\) posiciones de alguno de los tramos.
Eligiendo \(d=6,\varepsilon=1/64\) se obtiene \(4U<k+20R\).
La cobertura total exige \(R>3k/20\). Para cualquier fracción fija
\(\eta>0\), se pueden fijar primero \(d,\varepsilon\) con
\(15/2^d+\varepsilon<\eta/2\). Si \(R=o(k)\), fuera de un conjunto
de peso finito dependiente de \(\eta\), no se cubre ni \(\eta k\)
para \(k\) suficientemente grande. Esta es la respuesta para un número
de cambios que crece despacio. Es un enunciado con excepciones sobre
orígenes. El [precio para R fijo](../../raton20261212/PRECIO_DE_LAS_IMITACIONES.md)
trata el tamaño de cada origen bajo otras hipótesis.

Pruebas en [FrecuenciaBloques](lean/FrecuenciaBloques.lean),
[Deslizantes](lean/Deslizantes.lean), [TramosElegidos](lean/TramosElegidos.lean)
y [CosturaFases](lean/CosturaFases.lean).

## Cuántos cambios hace normalmente una rama

El lector óptimo de Camaleonas da el número mínimo \(M(n,z)\) de
tramos desde \(z\) en \(n\) canciones, reiniciándose en el comienzo de
la ventana. La tasa central resulta ser

\[
 \alpha=\frac{718234}{2905901}=0{,}247163\ldots
\]

Se resuelven en racionales las ecuaciones de los 29 estados. Si un bit
lleva de \(s\) a \(s'\) con cobro \(a\), el incremento
\(a-\alpha+(V(s')-V(s))/2905901\) toma dos valores opuestos con
magnitud a lo sumo \(1451704/2905901<1/2\).
El valor inicial es 2.905.901 y todos los potenciales están entre 1
y ese valor. Al sumar, el término de borde cuesta menos de uno.
Lean comprueba las ecuaciones enteras. La misma prueba sirve para el
incremento de impares menos \(1/2\).

Poner \(L(k)=3(\lfloor\log_2(k+1)\rfloor+1)+3\) y
\(e(k,n)=\sqrt{2n\ln(k+1)}\). En un período de \(2^k\) orígenes
la fracción de excepciones al siguiente **conjunto simultáneo** de
conclusiones es a lo sumo \(6/(k+1)^2\).
En cada intervalo \([i,i+n)\subseteq[0,k)\) de longitud \(n>0\),
con \(z=T^i x\) y \(P\) su cantidad de entradas impares, se cumple

\[
 |P-n/2|<e(k,n),\qquad
 n\alpha-e(k,n)<M(n,z)<n\alpha+e(k,n)+1.
\]

Toda copia contenida en el prefijo mide menos de \(L(k)\).
Se puede elegir la ventana después de observar el baile.
El momento exponencial de \(n\) incrementos centrados es a lo sumo
\(\exp(nu^2/8)\). El coste de una desviación en una ventana es a lo sumo
\(2/(k+1)^4\) por lector. Hay como máximo \((k+1)^2\) ventanas.
Para una copia larga se suman las quince firmas sobre los comienzos.
La cota simultánea también vale con excepciones de peso finito para los
plazos y las progresiones del apartado anterior.

Además, si \(x\ge 2^k\), en **cada** una de esas ventanas con
\(n\ge21\) y \(n\ge200\ln(k+1)\) se obtiene

\[
 T^{i+n}x<T^i x,\qquad 400M(n,T^i x)\le161n+350 .
\]

El primer resultado usa \(5P\le3n\) y una cota del término aditivo.
El segundo sitúa el coste aún por debajo del umbral suficiente de
Camaleonas. En particular el descenso desde el origen puede haberse
producido mucho antes de detectar ese umbral.

- [Cálculo racional](control/balance_fases.py) y [potenciales](evidencia/balance_fases.txt).
- [JuegoEquilibrado](lean/JuegoEquilibrado.lean), [SaltoTipico](lean/SaltoTipico.lean)
  y [TasaCamaleonas](lean/TasaCamaleonas.lean).
- [VentanasComunes](lean/VentanasComunes.lean), [ReiniciaVentana](lean/ReiniciaVentana.lean)
  e [ImitacionLarga](lean/ImitacionLarga.lean).
- [PatronComun](lean/PatronComun.lean) y [DescensoEnVentana](lean/DescensoEnVentana.lean).

## Si el cantinero sólo mira a quienes siguen separados

Usar los estados de Banthia \(p=(a,b)\), \(q=(a',b')\), que representan
\(3^a x+b,3^{a'}x+b'\). Al consumir las mismas cifras bajas de \(x\),
cada exponente suma los pasos impares de su rama. El desnivel es la
diferencia absoluta de exponentes, incluidos los iniciales. En particular
\(x,3x+2\) empiezan con desnivel 1. En un período \(x=c+wi\),
\(0\le i<2^k\), \(w\) impar, si el desnivel inicial supera \(B\),
la fracción que lo mantiene **estrictamente mayor que B en cada fecha**
del 0 al \(k\) es al menos \(1/\sqrt{1+3k}\).

La prueba usa la distancia \(g\) sobre la barrera, truncada en cero.
Por encima de ella los hijos o bien conservan el desnivel o bien lo cambian
en una unidad en direcciones opuestas. Se detiene el proceso al tocar la
barrera. La función \(3(M^2-j)g-g^3\) con \(j\) pasos restantes queda
por debajo del promedio de sus dos continuaciones. En el extremo vale
a lo sumo \(2M^3\) y se anula en cero. Elegir \(M^2=g_0^2+3k\)
da la cota inferior \(g_0/M\).

En esa muestra exigir también el patrón simultáneo anterior **en las dos
ramas** cuesta como máximo \(12/(k+1)^2\) de la muestra total, aun si el
filtro observa los dos recorridos enteros. La fracción de excepciones
condicionada a la separación sostenida es por tanto a lo sumo
\(12\sqrt{1+3k}/(k+1)^2\). Tiende a cero. Para estados iniciales
distintos sin hipótesis de desnivel se tiene el mismo descuento sobre
la fracción de estados aún distintos al corte. Igualar estados significa
igualar la familia afín completa. Una igualdad de valores concretos con
dos relojes libres requiere su propia comprobación.

Pruebas en [SeparacionSostenida](lean/SeparacionSostenida.lean) y
[ColaConPatron](lean/ColaConPatron.lean). Las ramas pueden depender
fuertemente entre sí. El producto de dos probabilidades marginales
carecería aquí de justificación.

### Tres usos con distinto origen

[BaileComun](lean/BaileComun.lean) conserva los siguientes enunciados
al exigir simultáneamente el patrón en todas las ventanas y el control de
copias de seis con tolerancia \(1/64\).

1. **Costura del padre.** Marcar las clases cuyo menor positivo está en
   \(a+wt\), \(a>1\). Para cualquier \(D,B\) fijos y divisor de plazo
   \(m>0\), retirar el padre equivale a la finitud de la serie de \(1/x\)
   sobre los desacuerdos `Difiere` seleccionados. Se reúnen en una familia
   \(x,\ldots,x+2D\), mientras \(3x+3D+2\) queda lejos. La marca vale
   en \(x\) y falla en el segundo lado. Aquí el padre señala dónde
   buscar el mínimo. El observador \(x\) puede estar en otro resto.
2. **Fila 19.** Para \(q=24t+19\), comparar \(4q-2,4q-1\).
   Para cada \(B\) la serie de \(1/q\) de pares rápidos con gran desnivel
   al corte diverge. También se conserva la divergencia para las barreras
   de relojes libres en la frontera de la propiedad de visitar **un**
   \(212383+589824t_0\) fijo. Visitar un número concreto y compartir
   componente son propiedades distintas.
3. **Vecinos literales.** Para cada uno de los 6.800 restos \(r\)
   y cualquier \(B\), tomar \(x=r-1+589824t\), \(k=\lfloor\log_2 x\rfloor\).
   La serie de \(1/t\) sobre los parámetros positivos con ambas ramas
   rápidas, desnivel mayor que \(B\) y razón de valores mayor que \(3^B\)
   al corte diverge aun bajo estos controles. `Rapido` significa llegar
   bajo la potencia 42 del logaritmo binario entero en como máximo
   512 veces ese logaritmo, con el reloj de [Rapidos](lean/Rapidos.lean).
   Las dos ramas pueden acabar reuniéndose.

El último punto usa [ComparaPadres](lean/ComparaPadres.lean),
[DesnivelPadres](lean/DesnivelPadres.lean) y [PilotoFases](lean/PilotoFases.lean).
En cambio la prueba finita con \(n,3n+2\) da 6.790 reuniones en los
primeros 16 pasos sobre los restos de Ratón, a la altura 7 para el
piloto. El segundo origen es mayor. Esta prueba por sí sola deja
intacto el contador de padres.

## Medición independiente

En cada familia se recorrieron **todos** los \(2^r\) valores de \(t\)
entre \(2^r\) incluido y \(2^{r+1}\) excluido, para \(r=6,10,16,20\).
Se fija \(K=\lfloor\log_2 x\rfloor\). Los grupos son reunión en la
primera o segunda mitad de K, o separación a K con desnivel a lo sumo 6
o mayor que 6. Los dos primeros se deciden por igualdad de valores con
un mismo reloj. En las dos familias centrales se suma 1 al exponente
inicial derecho. Estos son los resultados del último grupo para \(r=20\).

| Orígenes \(x,y\) | Pares lejos | Bajó \(y\) a K o antes | Última primera visita a 1 entre ambos lados |
|---|---:|---:|---:|
| \(t,3t+2\) | 38.651 | 34.642 | 373 |
| \(t,3t+26\) | 47.052 | 42.523 | 354 |
| \(96t+74,96t+75\) | 109.097 | 109.097 | 470 |
| \(212382+589824t,x+1\) | 82.168 | 71.003 | 582 |

Para esos 82.168 pares del piloto, cada lado aporta 3.223.589 pasos en
cada mitad. Las copias de al menos 12 contenidas en la mitad cubrieron
53.418 posiciones de A y 1.006.518 de B antes de K. En \([K,2K)\)
se contaron 57.482 y 56.777. La copia obligatoria del piloto explica
por sí sola \(12\cdot82168=986016\) posiciones antes de K.

- [Tabla completa](evidencia/salon.csv) y [cotejo](evidencia/contraste_salon.txt).
  Python usa los negativos y programación dinámica para todas las
  columnas en 4.352 pares. En el piloto grande se cotejan los tiempos
  agregados de primera visita sobre los 2.097.152 orígenes.
- [Ejemplos de 8.192 bits libres](evidencia/ejemplos_largos.csv).
  En cada familia se prueba \(t=2^{8192}+\lfloor\sqrt{j}\,2^{8192}\rfloor
  \bmod 2^{8192}\), con el resto tomado antes de sumar, desde \(j=2\)
  omitiendo cuadrados y parando en el primer desnivel mayor que 64.
  Así se eligió \(j=19\) en el piloto. En el primer tramo sus coberturas
  de 12 fueron 256 y 204 pasos, en el siguiente 129 y 194.
  La segunda mitad es medición finita. [La extensión](SALON_LARGO.md) incluye el control más allá de K.

Para reproducir desde esta carpeta con salida temporal se usan

```bash
tmp=$(mktemp -d)
python3 -B -I control/balance_fases.py --salida "$tmp/BalanceFases.lean"
g++ -std=c++17 -O3 -Wall -Wextra -Werror control/salon.cpp -o "$tmp/salon"
"$tmp/salon" 6 2048 6 10 16 20 > "$tmp/salon.csv"
python3 -B -I control/contraste_salon.py --tabla "$tmp/salon.csv" \
    --todos 6 10 --piloto 20 --B 6 --limite 2048 --salto 12
python3 -B -I control/ejemplos_largos.py --bits 8192 --salto 12 \
    --B 64 --ensayos 4096 --limite 100000 > "$tmp/ejemplos_largos.csv"
cmp evidencia/salon.csv "$tmp/salon.csv"
cmp evidencia/ejemplos_largos.csv "$tmp/ejemplos_largos.csv"
```

## Qué falta

Las cifras de un positivo se acaban. Las paridades de sus iterados
pueden seguir siendo impares, incluso tras consumir los bits disponibles
en el período inicial. Los resultados anteriores descartan la necesidad
de una imitación larga para una separación larga. Para retirar un padre
queda probar la finitud de la serie del primer apartado de los tres usos,
o conseguir una uve con un menor para cada parámetro por otra vía.
