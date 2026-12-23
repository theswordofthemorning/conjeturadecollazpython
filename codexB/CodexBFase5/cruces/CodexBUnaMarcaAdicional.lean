import CodexBCuandoCierranCuatroCifras

/- Codex B · R258. Una marca adicional a las 4^b listas
   distingue los dos comienzos de la única lista ambigua.
   La marca siguiente ya permite recuperar las b filas. -/
namespace CodexBUnaMarcaAdicional
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (lee de_sitio)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (mantiene)
open CodexBRetornoDeLetras (sitio)
open CodexBCuatroCifrasYElExtremo (cifra cota Igual compara)
open CodexBFinDeLosTres (recorta recupera)
open CodexBUltimoTipoSuficiente (Filas inicial)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {b x y : ℕ}
set_option maxHeartbeats 1450000

noncomputable def lista (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 => 3-cifra x+4*lista (U x) b

theorem techo (x b : ℕ) : lista x b<4^b := by
  induction b generalizing x with
  | zero => rw [lista];decide
  | succ b ih =>
    have h := ih (U x)
    rw [lista,pow_succ]
    omega

theorem mira : lista x b=lista y b ↔ Igual x y b := by
  induction b generalizing x y with
  | zero => simp [lista,Igual]
  | succ b ih =>
    have q := cota x
    have r := cota y
    rw [lista,lista]
    constructor
    · intro h
      rintro (_|i) l
      · change cifra x=cifra y
        omega
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
      exact (ih (x:=U x) (y:=U y)).mp (by omega) _ (by omega)
    intro h
    rw [show cifra x=cifra y from h 0 (by omega),ih.mpr (recorta h)]

theorem cero : lista x b=0 ↔ ∀ i<b, cifra (U^[i] x)=3 := by
  induction b generalizing x with
  | zero => simp [lista]
  | succ b ih =>
    have q := cota x
    rw [lista]
    constructor
    · intro h
      rintro (_|i) l
      · change cifra x=3
        omega
      rw [Function.iterate_succ_apply]
      exact (ih (x:=U x)).mp (by omega) _ (by omega)
    intro h
    have u : lista (U x) b=0 := ih.mpr
      (fun i l=>by simpa only [Function.iterate_succ_apply] using h (i+1) (by omega))
    rw [u,show cifra x=3 from h 0 (by omega)]

noncomputable def marca (b x : ℕ) : Fin (4^b+1) :=
  ⟨if lista x b=0 ∧ x%9=8 then 4^b else lista x b,by
    have t := techo x b
    split <;> omega⟩

theorem misma (p : Sitio x) (q : Sitio y) :
    marca b x=marca b y ↔ Igual x y b ∧ x%9=y%9 := by
  rw [Fin.ext_iff,←mira]
  unfold marca
  simp only
  have t := techo x b
  have u := techo y b
  have v : ∀ h : lista x b=lista y b, lista x b≠0 → x%9=y%9 := by
    intro h l
    rw [Ne,cero] at l
    push Not at l
    obtain ⟨i,r,f⟩ := l
    have a : Igual x y (i+1) := fun j k=>mira.mp h j (by omega)
    rw [←de_sitio p,←de_sitio q,recupera p q a f]
  constructor
  · intro h
    have z : lista x b=lista y b := by split_ifs at h <;> omega
    refine ⟨z,?_⟩
    by_cases a : lista x b=0
    · unfold Sitio at p q
      split_ifs at h <;> omega
    exact v z a
  rintro ⟨h,a⟩
  rw [h,a]

theorem dos (p : Sitio x) (q : Sitio y)
    (h : marca b x=marca b y) (g : marca b (U^[b] x)=marca b (U^[b] y)) :
    Filas x y b :=
  (compara p q).mpr ⟨((misma p q).mp h).1,((misma (mantiene p _) (mantiene q _)).mp g).2⟩

theorem exacta (p : Sitio x) (q : Sitio y) :
    Filas x y b ↔ marca b x=marca b y ∧ U^[b] x%9=U^[b] y%9 :=
  ⟨fun h=>⟨(misma p q).mpr ⟨((compara p q).mp h).1,inicial p q h⟩,h.2⟩,
    fun h=>(compara p q).mpr ⟨((misma p q).mp h.1).1,h.2⟩⟩

end CodexBUnaMarcaAdicional
#print axioms CodexBUnaMarcaAdicional.techo
#print axioms CodexBUnaMarcaAdicional.mira
#print axioms CodexBUnaMarcaAdicional.cero
#print axioms CodexBUnaMarcaAdicional.misma
#print axioms CodexBUnaMarcaAdicional.dos
#print axioms CodexBUnaMarcaAdicional.exacta

