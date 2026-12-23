import CodexBCincoConCualquierDemoraFija
import CodexBUnaMarcaAdicional

/- Codex B · R259. Precio exacto de recuperar b letras o
   incluso las b filas. Se emite una marca cada b enlaces.
   La lectura puede admitir márgenes fijos arbitrarios. -/
namespace CodexBAlfabetoOptimoPorBloque
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (lee)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (mantiene)
open CodexBUltimoTipoSuficiente (Filas)
open CodexBGruposDeCodigo (Regla cod)
open CodexBCincoConCualquierDemoraFija (indistinguibles)
open CodexBUnaMarcaAdicional (marca dos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {b a d x y q : ℕ}
set_option maxHeartbeats 1650000

def Mismas (b : ℕ) (g : ℕ → Fin q) (x y d : ℕ) :=
  ∀ i<d, g (U^[b*i] x)=g (U^[b*i] y)
def Vale (b : ℕ) (g : ℕ → Fin q) (a d : ℕ) :=
  ∀ ⦃x y⦄, Sitio x → Sitio y → Mismas b g x y d →
    ∀ i<b, lee (U^[i] (U^[a] x))=lee (U^[i] (U^[a] y))
def ValeTodo (b : ℕ) (g : ℕ → Fin q) (a d : ℕ) :=
  ∀ ⦃x y⦄, Sitio x → Sitio y → Mismas b g x y d → Filas (U^[a] x) (U^[a] y) b

theorem igual (e : Regla b) (h : cod e x d=cod e y d) : Mismas b e x y d := by
  induction d generalizing x y with
  | zero => exact fun _ l=>False.elim (by omega)
  | succ d ih =>
    rw [cod,cod] at h
    have f := congrArg (fun z=>z%(4^b)) h
    change ((e x).val+4^b*cod e (U^[b] x) d)%(4^b)=((e y).val+4^b*cod e (U^[b] y) d)%(4^b) at f
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (e x).isLt,Nat.mod_eq_of_lt (e y).isLt] at f
    rw [f] at h
    have t := ih (x:=U^[b] x) (y:=U^[b] y)
      (Nat.mul_left_cancel (show 0<(4:ℕ)^b by positivity) (Nat.add_left_cancel h))
    rintro (_|i) l
    · rw [mul_zero];exact Fin.ext f
    rw [Nat.mul_succ,Function.iterate_add_apply,Function.iterate_add_apply]
    exact t i (by omega)

theorem necesario (l : 0<b) {g : ℕ → Fin q} (h : Vale b g a d) : 4^b+1≤q := by
  by_contra! t
  let e : Regla b := fun x=>⟨(g x).val,(g x).isLt.trans_le (by omega)⟩
  obtain ⟨x,y,p,s,u,i,j,v⟩ := indistinguibles l e a d
  have f : Mismas b g x y d := fun k r=>Fin.ext (congrArg (@Fin.val (4^b)) (igual e u k r))
  exact v (h p s f i j)

noncomputable def emite (h : 4^b+1≤q) (x : ℕ) : Fin q :=
  ⟨(marca b x).val,(marca b x).isLt.trans_le h⟩

theorem suficiente (h : 4^b+1≤q) : ValeTodo b (emite h) 0 2 := by
  intro x y p r t
  have a := t 0 (by decide)
  have g := t 1 (by decide)
  rw [mul_zero] at a
  rw [mul_one] at g
  exact dos (b:=b) p r (Fin.ext (congrArg (@Fin.val q) a)) (Fin.ext (congrArg (@Fin.val q) g))

theorem menos {g : ℕ → Fin q} (h : ValeTodo b g a d) : Vale b g a d :=
  fun _ _ p s t=>(h p s t).1

theorem letras (l : 0<b) : (∃ (g : ℕ → Fin q) (a d : ℕ), Vale b g a d) ↔ 4^b+1≤q :=
  ⟨fun ⟨_,_,_,h⟩=>necesario l h,fun h=>⟨_,_,_,menos (suficiente h)⟩⟩

theorem filas (l : 0<b) : (∃ (g : ℕ → Fin q) (a d : ℕ), ValeTodo b g a d) ↔ 4^b+1≤q :=
  ⟨fun ⟨_,_,_,h⟩=>necesario l (menos h),fun h=>⟨_,_,_,suficiente h⟩⟩

theorem cinco : (∃ (g : ℕ → Fin q) (a d : ℕ), Vale 1 g a d) ↔ 5≤q := letras (by decide)

end CodexBAlfabetoOptimoPorBloque
#print axioms CodexBAlfabetoOptimoPorBloque.igual
#print axioms CodexBAlfabetoOptimoPorBloque.necesario
#print axioms CodexBAlfabetoOptimoPorBloque.suficiente
#print axioms CodexBAlfabetoOptimoPorBloque.letras
#print axioms CodexBAlfabetoOptimoPorBloque.filas
#print axioms CodexBAlfabetoOptimoPorBloque.cinco

