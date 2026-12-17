/- Si se salta una visita y se conserva una más tardía en una misma
   huella o componente, se obtiene un ciclo no trivial. -/
import UltimaHojaAntigua
namespace IntervaloVisitas
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal TrasladoBajadas
open RedHuellas ComponenteTerminal VisitaFuente RetornoFuente HojasComunes
open SumideroTerminal (elegir selector)
variable {C : Nat → Prop} {x s t a b n m i j k L H : Nat}

def Enlace (C : Nat → Prop) (x : Nat) := Cabe C x ∧
  ∀ t, C t → 0<t → Terminal t → ∀ P, Conserva elegir C P → (P t ↔ P (elegir x))

theorem prefijo (p : 0<x) (H : Nat) : Enlace (Hojas H x) x := by
  refine ⟨fun _ u => ⟨0,Nat.zero_le _,u⟩,?_⟩
  rintro t ⟨i,u,w⟩ _ _ P h
  have c : ∀ j, j≤i → Cabe (Hojas H x) (iterar j x) :=
    fun j r _ l => ⟨j,by omega,l⟩
  exact (ramas selector h (positivo p i) (c _ (Nat.le_refl _)) w (selector _ (positivo p i))).trans
    (HojasComunes.prefijo selector h p i c).symm

theorem componente (p : Admite L x) (H : Nat) : Enlace (Red L H x) x := by
  refine ⟨OrdenHuellas.inicial (SincroniaHuellas.inicial p H),?_⟩
  intro t q g s P h
  have v := HojasComunes.red selector h q (fun _ r => r)
  rw [fija selector g s] at v
  exact v.symm

theorem frontera (p : 0<x) (e : Cabe C x) (u : Acceso x t) :
    C t ∨ ∃ n s, Fuente n s ∧ C s ∧ Alcanza x s ∧ ¬Cabe C (18*n+13) ∧ Alcanza (18*n+13) t := by
  induction u with
  | inicio h => exact .inl (e _ h)
  | @mas a b m h w y ih =>
    rcases ih with g|⟨n,s,v,q,r,l,o⟩
    · by_cases k : C b
      · exact .inl k
      exact .inr ⟨m,a,w,g,((exacto p).mp h).1,fun z => k (z _ y),0,y.1⟩
    exact .inr ⟨n,s,v,q,r,l,trans (by omega) o (ProlongacionTotal.rama w y)⟩

theorem cadena (h : HojasComunes.Hacia elegir C s a) (g : 0<x) (p : Alcanza x a) :
    Alcanza x s := by
  induction h with
  | fin => exact p
  | paso v _ ih =>
    obtain ⟨n,w,_,rfl⟩ := v
    exact ih (trans g p (ProlongacionTotal.rama w (selector _ (by omega))))

theorem sinHueco (p : 0<x) (e : Enlace C x) (u : Acceso x t)
    (q : C b) (g : 0<b) (w : Terminal b) (h : Alcanza t b) :
    C t ∨ ∃ n s, Fuente n s ∧ Alcanza x s ∧ Periodico (Z n) := by
  rcases frontera p e.1 u with v|⟨n,s,f,a,r,l,o⟩
  · exact .inl v
  have c := HojasComunes.constante f l elegir
  have d := ((e.2 _ q g w _ c).trans (e.2 _ a (by have := (valor f).2; omega) f.2 _ c).symm).mpr
    HojasComunes.Hacia.fin
  exact .inr ⟨n,s,f,r,(periodo f).mp (cadena d (by omega) (trans (by omega) o h))⟩

theorem intervalo (p : 0<x) (e : Enlace C x) (u : Fuente n s) (v : Fuente m t)
    (a : iterar (i+2) x=Z n) (b : iterar (j+2) x=Z m)
    (h : i<j) (q : C t) :
    C s ∨ ∃ l r, Fuente l r ∧ Alcanza x r ∧ Periodico (Z l) := by
  have g : Acceso x s := (exacto p).mpr ⟨(preciso u).mpr ⟨_,a⟩,u.2⟩
  have w : Acceso (18*n+13) t := by
    apply (orden v).mpr
    refine ⟨j-(i+1),?_⟩
    rw [← a,← sumar,show i+2+(j-(i+1)+1)=j+2 by omega,b]
  have r := ((exacto (by omega : 0<18*n+13)).mp w).1
  obtain ⟨d,_,l⟩ := TrasladoBajadas.fecha u
  have y : Alcanza s (18*n+13) := ⟨d+1,by rw [l]; exact TerminalesHuella.uno (ramaD n)⟩
  exact sinHueco p e g q (by have := (valor v).2; omega) v.2
    (trans (by have := (valor u).2; omega) y r)

end IntervaloVisitas
#print axioms IntervaloVisitas.prefijo
#print axioms IntervaloVisitas.componente
#print axioms IntervaloVisitas.sinHueco
#print axioms IntervaloVisitas.intervalo
