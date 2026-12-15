# Ratón y Leonas · Basta un impar para bloquear las tres visitas durante los bloques

15 de diciembre de 2026 · [La barrera original](BARRERA_SALIDA.md) · [Las rachas](MESETA_UNIVERSAL.md) · [Tandas](TANDAS.md) · [Control](evidencia_bloques.txt)

**El umbral uniforme es s=1.** En cada uno de los 6800 padres, tras cualquier racha de s≥1 impares desde el corte 16, se pueden imponer E bloques de un par y tres impares, para cualquier E positivo. En cada uno de los 4E cortes fallan F y los dos derechos que necesitarían C₁ y C₂. Hay infinitos orígenes para cada elección de padre, s y E.

La longitud inicial puede fijarse antes de elegir cuántos bloques se exigen. La [primera barrera](BARRERA_SALIDA.md) necesitaba s≥4E+17. Con s=0 aparecen visitas en el primer paso. Por ejemplo, n=1654572891 pertenece al padre 116571, tiene tres bloques y T¹⁷(n)=T(1490797039)=2236195559 con visitante menor y pendiente admisible.

## Qué queda abierto

Usar T en positivos con T(x)=x/2 en el par y (3x+1)/2 en el impar. El reloj sigue después del 1. El peso cuenta las entradas impares antes de cada aplicación. En [Listo](MESETA_UNIVERSAL.md#qué-visita-se-admite) se exige m positivo menor que el origen, reloj j y pendiente 2ʲ·3^(p−pesoⱼ(m))≤9·2ᴴ con pesoⱼ(m)≤p. En H el centro y=Tᴴ(n) usa p=peso_H(n)+2. Los derechos 3y+1 y 3y+2 usan p+1. La afirmación `Falla` excluye las tres visitas.

Escribir T¹⁶(n)+1=2ˢq, q impar y W=3ˢq. En la salida x=W−1. Los E bloques equivalen a

    2^(4E) divide a 11W+27.

En cada padre módulo 589824 se obtiene una progresión de paso 589824·2^(s+4E). El coeficiente que se debe invertir para elegir el índice es impar. [La construcción](BloquesSalida.lean) admite cualquier umbral inferior de n. Para s fijo y entre las salidas de esa longitud la densidad relativa es 2^(1−4E). Al crecer E cambia la progresión. Ningún entero positivo puede cumplir todas esas divisibilidades, pues 11W+27 es positivo y fijo. La obstrucción afecta a estas tres reglas afines, y deja abierta la convergencia de cada trayectoria.

## Las cuatro posiciones

Tras E bloques completos, tomar la posición i+1 del siguiente, 0≤i<4. Escribir h=4E+i+1, u=3E+i, y=Tʰ(x) y d igual a 8,12,18,27 según i=0,1,2,3. Entonces

    2ʰ·(11(y+1)+d) = 3ᵘ·(11W+27).

La [identidad de posición](MarcaBloque.lean) incluye el peso u y la paridad de la última entrada. Al retroceder un paso del visitante al sitio z, la expresión 11(z+1)+d obliga a transformar d en 2d+11 si el paso fue par y en 2d/3 si fue impar y aún queda un factor tres. En este último caso se consume ese factor. La región

    d≥11,   d distinto de 12, 15, 18 y 27

se conserva en ambos movimientos. [La prueba por inducción](DesvioBloque.lean) da, si z=Tʲ(m), v=pesoⱼ(m), c≤v y 3ᶜ divide a 11(z+1)+d, la desigualdad

    11·3ᶜ ≤ 2ᶜ·3^(j−v)·d.

Al invertir un par se usa 2d+11≤3d. Un derecho 3y+a, a=1 o 2, tiene desplazamiento 3d+11(2−a), en la región anterior y a lo sumo 92. Si el último paso del centro fue impar y el del visitante fue par, el desplazamiento del predecesor es 2d+11 y también pertenece a la región.

## Cómo se quita la dependencia de E

Sea H el comienzo de los bloques y B=H−peso_H(n). Si

    2^(3K)·3^(B+K+2)·92 < 11·3^(3K),

la misma desigualdad vale para E≥K, porque los dos miembros se multiplican por 24 y 27 respectivamente al añadir un bloque. [El coste de pendiente](CosteBloque.lean) permite usar la cota anterior incluso si el peso del visitante es menor que c=3E. [El retroceso](RegresoBloque.lean) excluye ambos derechos, elimina el reloj cero y obliga al visitante del centro a llegar por su mismo último paso. Por eso, si se sabe que las tres visitas faltan en H+4K, [siguen faltando](MesetaBloque.lean) hasta el final de los bloques.

En los padres pendientes B≤5. Se puede usar K=84. La primera barrera cubre entonces el inicio para s≥353 y da una [primera prueba sin tope](BloquesSinTope.lean). Para bajar a uno hacen falta dos verificaciones adicionales.

### Del quinto al octogésimo cuarto bloque

Se sabe que 3^(u+2) divide a la expresión aumentada de cada derecho, pues s≥1. Sea w=13+u, e=E+6. Del presupuesto se deducen j≤v+e y 2ʲ·3ʷ≤2^(w+e)·3ᵛ. [La cuenta](CuentaBloque.lean) disminuye e al invertir un par y w al invertir un impar. [El descarte](CierreDesvio.lean) termina una rama si falla la cota de distancia o si el sitio es múltiplo de tres y el coste exige peso positivo. [Los 80 bloques](DesviosLotes.lean) se comprueban en el núcleo, para las cuatro posiciones y ambos derechos.

### Los cuatro primeros bloques

En el mismo destino derecho Y=3y+a, la identidad de posición se escribe

    2ʰ·11Y + 2ʰ·(3d+11(3−a)) = 3^(u+1)·(11·3ˢq+27).

Con q conocido módulo 3ᵍ se conoce Y módulo 3^(s+u+1+g). Simultáneamente se conoce T¹⁶(n) módulo 3ᵍ porque T¹⁶(n)+1=2ˢq. [El cruce](CruceCorto.lean) prueba dos descartes para el mismo q. Puede ser imposible que el origen alcance su residuo con al menos 11 impares y a lo sumo cinco pares. O puede ser imposible que un visitante alcance el suyo con el presupuesto permitido. Cuando ambas opciones siguen abiertas [se prueba la cifra ternaria siguiente](RamasCortas.lean). Se abren como máximo diez cifras. Desde s=5 se prueba directamente la raíz con q sustituido por 3^(s−5)q y con el presupuesto relajado a s=5.

[Los casos](CasosCortos.lean) y [su certificado](CortosLotes.lean) cubren ambos derechos salvo el de tipo 1 del primer paso. Allí el centro viene de un par 2 módulo 3 y el derecho sólo puede venir del derecho de tipo 2 anterior. [AntesBloque](AntesBloque.lean) reduce incluso el caso s=1 al certificado de dos impares levantando una cifra del mismo origen.

### Unión de los cortes

El reloj cero al centro queda fuera porque 3^(peso_H(n))>2ᴴ en cada uno de los nuevos cortes H. Si el centro lee un impar, una llegada alternativa por un par exige visitar el derecho de tipo 1 del corte anterior. Si lee el par del bloque, su imagen vale 1 módulo 3 y sólo puede provenir de ese par. [CentroBloque](CentroBloque.lean) y [DerechosBloque](DerechosBloque.lean) se unen en [los primeros 84 bloques](CuatroIniciales.lean). Después basta la desigualdad para K=84. [UnImparBloques](UnImparBloques.lean) demuestra el enunciado para cualquier E y el ejemplo en s=0.

## La frontera s=0

Para cada padre se impusieron cinco bloques desde 16. La tabla conserva los mismos orígenes al pasar de un corte al siguiente. C exige ambos lados en ese corte. La condición F se conserva hacia delante. Una visita lateral por sí sola no se cuenta como terna.

| Pasos desde 16 | Ninguna | Sólo F | Sólo C | Ambas |
|---:|---:|---:|---:|---:|
| 1 | 5660 | 1075 | 5 | 60 |
| 5 | 5660 | 1075 | 5 | 60 |
| 6 | 5655 | 1145 | 0 | 0 |
| 20 | 5655 | 1145 | 0 | 0 |

En 1135 padres F ya funciona al primer paso y en diez se incorpora en el sexto. De esos diez, cinco tienen terna desde el primero. Los otros 5655 padres siguen sin F ni C hasta el paso 20. [Las filas](bloques_s0_20261215.jsonl) guardan padre, s, E, representante, sitio inicial, primer plazo de F, plazos para cada derecho, plazos con terna y, si hay F, corte total, sitio, visitante, reloj y pendiente. [Los cuatro cortes](clases_bloques_20261215.jsonl) se registran como `abc_bloques`.

[El segundo control](verificar_bloques.py) levanta una cifra cada vez y salta grupos de pares al invertir. Para los 20 cortes comprueba también el orden al crecer el índice. No aparece una visita ausente en el representante con pendiente estrictamente menor que la del origen. Por [la inversión de visitas](ARBOL_FINITO.md#cómo-se-recupera-al-visitante) los recuentos clasifican las progresiones completas de cinco bloques. Los plazos de la tabla no se extrapolan a E ilimitado para s=0.

## Reproducción

Con los módulos ya indicados en [la barrera](BARRERA_SALIDA.md#reproducción), [las rachas](MESETA_UNIVERSAL.md) y [el árbol](ARBOL_FINITO.md), y la lista de padres exportada como en [la rama impar](RAMA_IMPAR.md#reproducción), ejecutar desde esta carpeta.

```bash
for i in DesvioBloque CosteBloque RegresoBloque PosicionBloque MesetaBloque BloquesSinTope \
         CuentaBloque CierreDesvio DesviosLotes ArbolResiduo CasosCortos CortosLotes \
         CruceCorto RamasCortas MarcaBloque DerechosBloque AntesBloque CentroBloque \
         CuatroIniciales UnImparBloques
do
    lean -o "$LEAN_PATH/$i.olean" "$i.lean" || exit 1
done
python3 -B control_bloques.py --salida "$LEAN_PATH" --bloques 5 --rachas 0 1 2 3 4 5 --extensos 84 85 256
python3 -B verificar_bloques.py --salida "$LEAN_PATH" --pendientes "$LEAN_PATH/pendientes.txt" --bloques 5 --plazos 1 5 6 20
```

Los teoremas pasaron Lean 4.32.2 con `#print axioms` y como máximo propext, Classical.choice y Quot.sound. Los recuentos de s=0 tienen doble control entero. [El primer recorrido](control_bloques.py) prueba las visitas en los primeros veinte cortes para s de 0 a 5 y contrasta por iteración la identidad de altura y peso en los bloques 84, 85 y 256 para s=1, 5 y 353. El control extenso se refiere sólo a la identidad.

[La separación variable](PARES_SEPARADOS.md) extiende el resultado a cualquier cantidad de impares entre pares desde dos en adelante e incluye todos los prefijos.
