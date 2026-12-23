import CodexBParadaPrecio

/- Codex B · Evaluar la flecha L* en el propio centro.
   La definición ejecutable no llama a L ni construye copias. -/
namespace CodexBAlgoritmoPrecio
open CodexBRecorrido CodexBLimiteL CodexBLecturaCima CodexBCimaSube
open CodexBParadaPrecio CodexBMinimoPrecio CodexBPrecioTecho CodexBCima CodexBFila
variable {b x : ℕ}

def seleccion (a : Par) (b : ℕ) : Option Par → ℕ
  | none => a.2
  | some (k,c) =>
    let z := CodexBMinimoPrecio.calcula c k (b+1)
    if Mejora a.2 (a.1+k) z.2 z.1 then a.2 else z.2

def retirado (b : ℕ) : ℕ :=
  let a := CodexBMinimoPrecio.calcula b 0 (b+1)
  seleccion a b (salta b a.1 a.2)

def siguiente (x : ℕ) :=
  if x%2=1 ∧ x%3≠2 then retirado (cima x-1) else x

theorem lee (h : (b+1)%6=2) : Lee b (retirado b) := by
  let a := CodexBMinimoPrecio.calcula b 0 (b+1)
  have u : Izquierda b a.1 a.2 :=
    CodexBMinimoPrecio.correcto (CodexBLecturaCima.existe h)
  have v := valido u
  change Lee b (seleccion a b (salta b a.1 a.2))
  cases g : salta b a.1 a.2 with
  | none =>
    rw [g] at v
    exact v
  | some z =>
    rcases z with ⟨k,c⟩
    rw [g] at v
    have w : Siguiente b k c := v
    have m := CodexBMinimoPrecio.correcto (CodexBCimaSube.existe w h)
    have q := CodexBRetiradoPrecio.por_precio w u m
    simp only [seleccion]
    convert q using 1
    congr 1

theorem correcto (x : ℕ) : siguiente x=limite x := by
  unfold siguiente
  split
  · rename_i p
    have r := es_cima p.1
    have u : cima x=cima x-1+1 := by omega
    exact (limite_de_lee p u (lee (CodexBTechoFisico.altura (retiro p u)))).symm
  rename_i p
  have e : ∀ t, 0<t → L (x+6*t)=x+6*t := by
    intro t _
    apply ite_eq_right
    exact mt (CodexBEntornoZona.admite6 x (6*t) (dvd_mul_right _ _)).mp p
  exact (CodexBRectaFisica.intercepto (regular x) (by decide : 0<6) e).symm

end CodexBAlgoritmoPrecio

#print axioms CodexBAlgoritmoPrecio.lee
#print axioms CodexBAlgoritmoPrecio.correcto
