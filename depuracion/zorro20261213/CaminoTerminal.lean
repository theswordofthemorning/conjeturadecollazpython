/- Se pueden cambiar las elecciones en cada salto. Se deja 1 fijo
   para tratar todas las trazas como sucesiones infinitas. -/
import ParesRelativos
import SalidaExacta
namespace CaminoTerminal
open Salidas Copa VecinasPrefijo TerminalesHuella FuenteTerminal ComponenteTerminal
open ParesRelativos TrasladoBajadas

def Salto (s t : Nat) := (s=1 ∧ t=1) ∨ ∃ n, Fuente n s ∧ Hoja (18*n+13) t
def Traza (x : Nat) (f : Nat → Nat) :=
  Hoja x (f 0) ∧ ∀ i, Salto (f i) (f (i+1))
variable {x s t d i j : Nat} {f e : Nat → Nat}

theorem ventaja (p : Salto s t) : Ventaja s t 1 := by
  rcases p with ⟨rfl,rfl⟩|⟨_,g,h⟩
  · exact ⟨2,0,by decide,by decide⟩
  exact ParesRelativos.flecha g h

theorem alcance (p : Salto s t) : Alcanza s t := by
  rcases p with ⟨rfl,rfl⟩|⟨_,g,h⟩
  · exact ⟨0,mismo _⟩
  exact ProlongacionTotal.rama g h

theorem destino (p : Salto s t) : Terminal t := by
  rcases p with ⟨rfl,rfl⟩|⟨_,_,h⟩
  · intro b w; unfold Baja at w; omega
  exact h.2

theorem terminal (p : Traza x f) (i : Nat) : Terminal (f i) := by
  cases i with
  | zero => exact p.1.2
  | succ k => exact destino (p.2 k)

theorem desde (g : 0<x) (p : Traza x f) (i : Nat) : Alcanza x (f i) := by
  induction i with
  | zero => exact ⟨0,p.1.1⟩
  | succ i ih => exact trans g ih (alcance (p.2 i))

theorem diferencia (p : Traza x f) (i d : Nat) : Ventaja (f i) (f (i+d)) d := by
  induction d with
  | zero => exact ⟨0,0,rfl,by simp [pares]⟩
  | succ d ih => exact componer ih (ventaja (p.2 (i+d)))

theorem prefijo (p : Traza x f) (i : Nat) : Ventaja x (f i) i := by
  have u := componer (ParesRelativos.ruta p.1.1) (diferencia p 0 i)
  simpa using u

theorem hereda (p : Ventaja x s d) (r : Repite s) : Repite x := by
  obtain ⟨i,j,h,_⟩ := p
  obtain ⟨a,b,l,u⟩ := r
  refine ⟨i+a,i+b,by omega,?_⟩
  rw [sumar,sumar,h,← sumar,← sumar,Nat.add_comm j a,Nat.add_comm j b,sumar,sumar,u]

theorem repite (p : Traza x f) (h : i<j) (q : f i=f j) : Repite x := by
  have u := diferencia p i (j-i)
  rw [show i+(j-i)=j by omega,← q] at u
  exact hereda (prefijo p i) (propia u (by omega))

noncomputable def siguiente (e : Nat → Nat) (s : Nat) :=
  open Classical in
  if p : ∃ n, Fuente n s then e (18*Classical.choose p+13) else 1

theorem regla (e : Nat → Nat) {n : Nat} (h : Fuente n s) :
    siguiente e s=e (18*n+13) := by
  have p : ∃ n, Fuente n s := ⟨_,h⟩
  unfold siguiente
  rw [dif_pos p, indice (Classical.choose_spec p) h]

theorem valido (u : Selector e) (g : 0<s) (h : Terminal s) :
    Salto s (siguiente e s) ∧ 0<siguiente e s := by
  by_cases w : s=1
  · have q : ¬∃ n, Fuente n s := by
      rintro ⟨n,p⟩
      have := (valor p).2; omega
    unfold siguiente
    rw [dif_neg q]
    exact ⟨.inl ⟨w,rfl⟩,by omega⟩
  obtain ⟨n,p⟩ := corresponde g h w
  rw [regla e p]
  have t := u (18*n+13) (by omega)
  exact ⟨.inr ⟨n,p,t⟩,(cota (by omega : 0<18*n+13) (Classical.choose_spec t.1)).1⟩

noncomputable def cadena (e : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => e x
  | i+1 => siguiente e (cadena e x i)

theorem existe (u : Selector e) (g : 0<x) : Traza x (cadena e x) := by
  have estado : ∀ i, 0<cadena e x i ∧ Terminal (cadena e x i) := by
    intro i
    induction i with
    | zero => exact ⟨(cota g (Classical.choose_spec (u _ g).1)).1,(u _ g).2⟩
    | succ i ih =>
      obtain ⟨l,r⟩ := valido u ih.1 ih.2
      exact ⟨r,destino l⟩
  exact ⟨u _ g,fun i => (valido u (estado i).1 (estado i).2).1⟩

end CaminoTerminal
#print axioms CaminoTerminal.desde
#print axioms CaminoTerminal.diferencia
#print axioms CaminoTerminal.repite
#print axioms CaminoTerminal.existe
