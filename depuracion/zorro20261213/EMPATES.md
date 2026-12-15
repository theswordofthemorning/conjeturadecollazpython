# Tritonas · Elegir la menor pareja cuando los relojes empatan

14 de diciembre de 2026 · [El último intercambio](ULTIMO_INTERCAMBIO.md) · [Recorrido](RECORRIDO.md) · [Lean](Empates.lean) · [Cálculo](control_empates.py)

**Hay un conjunto fijo y decidible de preguntas con un número sublineal de elementos hasta X.** Para que valga Collatz es necesario y suficiente que en ese conjunto la llegada de x a 1 implique la de 3x+2. El criterio de selección compara dos parejas a la vez, sin exigir que ninguno de los dos recorridos descienda. La equivalencia está en Lean. La cota de cardinalidad se demuestra abajo por escrito.

T divide al par por dos y lleva el impar a (3n+1)/2 en los positivos, aun después de 1. Sea S la clase 8 módulo 12. Se usan [Derecha y Acuerdo](ULTIMO_INTERCAMBIO.md) para la implicación de izquierda a derecha y la equivalencia de llegadas.

## La selección decidible

Fijar H≥2 y B=3·2ᴴ. Para r∈S, 0<r<B, se anotan los cuatro datos

    Tᴴr, Tᴴ(3r+2), peso de r, peso de 3r+2.

Cada peso cuenta los sitios impares de su recorrido en las fechas 0,…,H−1. Llamaremos firma a esta cuádrupla ordenada. Conservar de cada firma sólo el menor r. Se dice que x∈S es primera en su bloque a plazo H si su resto módulo B está entre los conservados.

**Regla.** Para cada x usar H(x)=2+⌊log₂ x⌋. Exigir Derecha(x) sólo si x es primera en su bloque a ese plazo. La regla deja a lo sumo

    2²⁹ (1+log₂ X) X^(29/30)

preguntas hasta X para X≥1. La constante es holgada. La conclusión relevante es que la proporción tiende a cero. La selección puede decidirse para cada entero sin conocer la terminación de ningún recorrido.

**Equivalencia.** Al aumentar r en Bt, ambos pesos se conservan. Los sitios aumentan en 3^(p+1)t y 3^(q+2)t para pesos p y q. Es [la identidad de levantamiento](Reinicios.lean). Si queda un resto menor con la misma firma, al trasladarlo por el mismo Bt se obtiene z∈S menor que x y los dos sitios en H son idénticos por separado. Se transporta Derecha(z) a Derecha(x). La inducción fuerte sobre x basta incluso si el plazo se elige de modo diferente en cada x. [La implicación sobre S](ULTIMO_INTERCAMBIO.md#de-una-sola-implicación-a-collatz) concluye. Véase `plazoVariable` en [Empates.lean](Empates.lean), para cualquier función d(x) con H(x)=2+d(x).

También se puede pedir Derecha sólo a las primeras en **todos** los plazos a la vez. Si alguna no lo es, basta uno de sus testigos para reducir x. La versión de plazo variable evita tener que decidir una condición infinita.

## Qué se gana al permitir adelantos

Para un H **fijo**, Corto(H,x) exige que los dos sitios de la pareja en H sean mayores que 2 y coincidan en algún orden con los de (z,3z+2) en j<H, para z positivo y 3∣z+1. Se permite z impar. El teorema `porBloques` da otra equivalencia con Collatz. Basta Acuerdo en las primeras del bloque que además carecen de Corto.

Se ordenan los posibles desacuerdos primero por el tiempo t que tarda el lado convergente, **a partir de H**, en estar en {1,2}, y después por x. Un empate entre parejas conserva la llegada a ese conjunto en H+t y reduce x. Esto vale incluso con t=0. Un adelanto requiere t>0. En la pareja con argumento z se llega al conjunto en j+t≤H+t−1. Al normalizar z por pasos impares comunes, ese lado sigue en {1,2} a la fecha H+t−1, pues el conjunto es estable. La salida par se fusiona o pertenece a S. En el segundo caso el tiempo ha disminuido. El argumento usa el mismo H en toda la inducción. El [plazo individual](PLAZO_LOGARITMICO.md) permite también adelantos y empates con fechas diferentes para cada pareja.

Por ejemplo, en toda la familia

    x=92+384t,   z=104+432t,   t≥0,

la pareja de x en siete pasos y la de z en cuatro llegan a (20+81t,59+243t). Aquí z>x. El primer empate de firmas en los bloques se produce en H=14 para cuatro pares de restos. Los mayores son 7700, 10292, 28916 y 43412, los menores se obtienen restando 12. Lean comprueba la familia de siete y el empate de 7700. La primera fecha y la lista completa hasta ella se obtienen por enumeración.

| H | Densidad de Corto en S | Firmas distintas / restos | Densidad que se conserva |
|---:|---:|---:|---:|
| 6 | 1/16 | 16/16 | 15/16 |
| 7 | 1/8 | 32/32 | 7/8 |
| 10 | 31/96 | 256/256 | 65/96 |
| 12 | 3785/9216 | 1024/1024 | 5431/9216 |
| 14 | 97/192 | 4092/4096 | 3037/6144 |
| 17 | 533515/884736 | 32619/32768 | 351005/884736 |

Son densidades naturales para cada plazo por separado. A plazos cortos dominan los adelantos. La cota asintótica siguiente usa solamente los empates.

## Cuántas firmas quedan

Escribir H=d+2. Sean N_d las firmas distintas del bloque y δ_d=N_d/2ᵈ, pues hay 2ᵈ restos. Se demostrará

    δ_d ≤ 2²⁷ (d+1) θᵈ,     θ=977/1000.

Al pasar de d−1 a d se puede descartar cualquier resto que no fuera primero y sus dos levantamientos. En efecto, si había otro menor con igual firma, se levanta por el mismo bit y en la fecha siguiente vuelve a tener firma idéntica. Por iteración, todo primer resto a d ha de proyectarse a uno primero a d−l para cada 0≤l≤d.

### Dos recorridos y sus errores

Tras los dos pasos iniciales se está en r/4 y 9r/4+2. En los d pasos restantes sean p y q los números de impares. Los sitios finales a y b satisfacen

    a = 3ᵖ r/2ᴴ + u,       b = 9·3ᑫ r/2ᴴ + v.

Los errores u,v empiezan en 0 y 2. En cada paso de paridad ε el error e pasa a (3^ε e+ε)/2. Son no negativos y están acotados por 3ᵖ y 3·3ᑫ respectivamente, por suma de la serie geométrica de los términos añadidos. Por tanto a<4·3ᵖ y b<4·3^(q+2).

En el bloque uniforme, los d bits de paridad de **cada** lado tras los dos iniciales son uniformes. También lo son los l bits finales una vez fijado el resto inferior a plazo H−l. Al levantar un bit del origen, el sitio de cada lado cambia en un número impar por la identidad de levantamiento. Esto basta sucesivamente para obtener la biyección de palabras en cada lado. En ningún paso se postula independencia entre lados.

### Firmas con errores moderados

Tomar U=512² y m=⌊609d/1000⌋. La proporción con p>m o q>m es a lo sumo 2θᵈ. Para cada lado se aplica la desigualdad de Markov a (609/391)^p o (609/391)^q. La base obtenida para α=609/1000 es

    1 / [2 α^α (1−α)^(1−α)] < θ.

En las demás firmas con u,v≤U y pesos p,q fijos se elige la coordenada de mayor pendiente. Si L=max(p,q+2), hay a lo sumo 4·3ᴸ valores de esa coordenada. Para cada uno, la otra difiere de la primera multiplicada por la razón de pendientes en un valor entre −U y U. Hay a lo sumo 2U+1 posibilidades. Sumando,

    Σ_{p,q≤m} 3^max(p,q+2) ≤ 9 Σ_{i=0}^m (2i+1)3ⁱ ≤ 27(m+1)3ᵐ.

Como 3^(609/1000)/2 < θ, el aporte conjunto de las firmas moderadas y de las de peso alto a δ_d es a lo sumo 2²⁶(d+1)θᵈ. Se usa 108(2U+1)+2 < 2²⁶.

### Firmas con un error grande

Sea R_l el producto de los multiplicadores 3^ε/2 en los últimos l pasos de un lado, R₀=1. Condicionando al resto inferior a plazo H−l, la media de √R_l en ese lado es ρˡ con ρ=(1+√3)/(2√2)<966/1000. El error final es el inicial multiplicado por R_d más una suma con términos a lo sumo R_l/2 para 0≤l<d.

Si algún error excede U, el indicador de ese suceso queda acotado por (√u+√v)/512. Se expande cada raíz usando subaditividad. En el término de longitud l se exige sólo que el resto inferior sea primero a d−l, condición necesaria para el resto considerado. Así se puede tomar la media condicional anterior. La suma de coeficientes de los dos lados es a lo sumo 2 para cada l, incluido l=d. Se obtiene

    δ_d ≤ 2²⁶(d+1)θᵈ + (2/512) Σ_{l=0}^d ρˡ δ_{d−l}.

El término l=0 se absorbe. En efecto, al dividir por (d+1)θᵈ y tomar el máximo hasta d, el multiplicador de ese máximo está acotado por (2/512)/(1−ρ/θ)<1/2. Resulta la cota anunciada para δ_d.

Por último, en 2ᵈ≤x<2^(d+1) el plazo elegido es d+2 y x pertenece al primer bloque. Se conservan como mucho N_d≤2²⁷(d+1)·2^(29d/30), ya que 2θ³⁰<1. Al sumar hasta ⌊log₂ X⌋ se usa 1/(1−2^(−29/30))<4. Esto prueba la cota para X sin intercambiar ningún límite de densidades.

## Cómo se contó Corto

Para cada r de S en el bloque de H, los sitios en x=r+3·2ᴴt tienen forma (a+3^(P+1)t,b+3^(Q+1)t), donde P y Q son los pesos totales, **sumando una unidad al derecho** por su coeficiente inicial tres. Para cada j<H, recorrer z₀≡2 módulo tres entre 1 y 3·2ʲ−1. Los sitios en z=z₀+3·2ʲs tienen la misma forma con datos c,e,R,V, en ambos órdenes.

Dos semirrectas con pendientes relativas diferentes se cortan a lo sumo una vez. Para aportar densidad han de coincidir la diferencia Q−P y el término

    3^max(P−Q,0) b − 3^max(Q−P,0) a.

En ese caso basta a+3^(P+1)t≡c módulo 3^(R+1), porque s será no negativo salvo un inicio finito. El resultado es vacío, total o una clase de t módulo una potencia de tres. Al unirlas se omiten las incluidas en otras. Para H fijo los sitios ≤2 y los cruces aislados sólo afectan a un conjunto finito. El test físico de cada individuo se conserva en el enunciado de Lean.

El contraste independiente hasta H=10 invierte T desde los dos sitios finales con antecesores 2w y, si w≡2 módulo tres, (2w−1)/3. Se prueba un período completo de longitud 3^max(0,H−max(P,Q)) porque R,V≤H y R−P=V−Q en las rectas coincidentes. Se empieza en t=3^(4H+4). En un cruce aislado el determinante entero de los dos vectores directores tiene módulo al menos 1, y tanto las coordenadas iniciales como los incrementos son menores que 3^(H+3) por la fórmula afín. Por Cramer t≤2·3^(2H+6), inferior al inicio del contraste para H≥2. El mismo inicio excede el necesario para que s sea no negativo en cada recta común.

## Comprobaciones

Desde esta carpeta tras [compilar UltimoIntercambio](ULTIMO_INTERCAMBIO.md#alcance-y-reproducción),

```bash
set -eo pipefail
lean -R .. -o "$LEAN_PATH/Empates.olean" Empates.lean
python3 -B control_empates.py --hasta 17 --contraste 10 | diff -u evidencia_empates.txt -
```

[Control](control_empates.py) y [salida exacta](evidencia_empates.txt). El cálculo contrasta la tabla completa de firmas con la que sólo levanta los representantes anteriores, verifica los dos recuentos de adelantos hasta diez y las desigualdades de constantes con enteros. Lean 4.32.2 certifica las reducciones y los ejemplos indicados, con propext, Classical.choice y Quot.sound como únicos axiomas consultados en conjunto. La prueba de la cota y el cálculo de densidades quedan fuera de Lean. Sigue abierta Derecha sobre los representantes.
