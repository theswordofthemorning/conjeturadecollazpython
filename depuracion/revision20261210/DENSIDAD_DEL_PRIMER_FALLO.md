# Vicuñas. Cuánta parte de una progresión recibe la primera visita posible

Usamos T, A, los dos relojes y los tres objetivos de la [ficha de las fechas](RELOJ_DEL_PRIMER_TRIT_LIBRE.md). La medida es la densidad natural **dentro** de la progresión binaria y ternaria fijada. El suceso pide algún encuentro con 0≤j≤H y h hasta la primera fecha del objetivo correspondiente. Una semilla con varios encuentros cuenta una sola vez.

| Cifras M con H=3 | Mejora en A, h y fracción | Origen adicional hasta 2x | Origen menor que x |
|---:|---:|---:|---:|
| 7 | 16 · 4/9 | 16 · 1/9 | 18 · 1/81 |
| 8 | 17 · 1/3 | 21 · 1/81 | 23 · 1/729 |
| 9 | 19 · 1/3 | 23 · 1/243 | 25 · 1/2187 |

Referencia 737902/6385. Por ejemplo, con M=7 el paso 18 permite un visitante menor exactamente en 1/81 de la progresión. Los demás miembros pueden recibirlo a un plazo posterior. A cada plazo fijo la ley vale salvo finitos representantes iniciales que puedan invertir una comparación afín.

Escribamos x=x₀+Pℓ, P=2^(H+3)3ᴹ. En el sitio j, cada palabra inversa da un origen (N+Sℓ)/d, con d potencia de tres. Para E se pasa a (2N,2S,d) y para O a (2N−d,2S,3d). Exigimos d∣N+Sℓ. La integridad final también impone todas las intermedias, pues al quitar una inversión sólo hay que cancelar un factor 2 frente a una potencia de 3. La paridad de cada paso directo es automática. Para A hace falta en su lugar 3d∣N+Sℓ y N≡3d mod 8. Aquí 8∣S ya en el sitio j, y las inversiones mantienen ese factor.

La congruencia lineal es vacía o da una sola clase ternaria de ℓ. Se comparan S/(dP) y K para la desigualdad de tamaño. En caso de igualdad se usa el término constante exacto y para K=2 se retiran las cuatro funciones afines conocidas. En las clases solubles hay una cola de representantes positivos. Dos clases de módulos potencias de tres son disjuntas o una contiene a la otra. Se descartan las que ya estén contenidas y se suman las fracciones recíprocas de los módulos restantes. Esta cuenta también encuentra la primera hora al recorrer h desde cero.

El [verificador](cotejar_densidad_del_primer_fallo.py) sólo usa la fecha del algoritmo de frontera como tope de exploración. Regenera las palabras, las congruencias y los mínimos desde cero. La [salida](evidencia_densidad_del_primer_fallo.txt) incluye la segunda referencia 784445/11513 con H=5. El conteo es entero y la ley para ventanas arbitrarias tiene prueba escrita.
