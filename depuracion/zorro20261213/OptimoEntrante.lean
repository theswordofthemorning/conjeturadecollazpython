/- Dos clases de terminales sin antecesor de coste inferior a seis. -/
import TerceraEntrante
import SeisEntrante
namespace OptimoEntrante
open Salidas Copa VecinasPrefijo TerminalesHuella PesoFlechas FuenteTerminal
open ListaTerminales CapasEntrantes FlechaDoble UmbralEntrante TerceraEntrante
variable {n s t x i j : Nat}

def Extremo (t : Nat) := t%243=61 ∨ t%243=142

theorem fuera (h : Extremo t) : t%81=61 := by unfold Extremo at h; omega

theorem corto (h : Corta n t) (a : Extremo t) : False := by
  have w := fuera a
  have e := necesarias h
  unfold Ecuaciones at e
  omega

theorem limite (w : Tercera x) : x%3≠2 ∧ 0<x := by unfold Tercera at w; omega

theorem noTres (w : Tercera x) (a : Extremo t) (d : I x i=(t,i)) : False := by
  have z := fuera a
  have ⟨b,g⟩ := limite w
  by_cases e : x=1
  · rw [e,(fin (by decide) (by
      intro b p
      unfold Baja at p
      omega) _).1] at d
    have := (Prod.mk.inj d).1
    omega
  have v := (justo (by omega) b d).1
  unfold Tercera at w
  omega

theorem noD (w : Tercera x) (a : Extremo t) (d : 4*t=3*x+1) : False := by
  unfold Extremo at a
  unfold Tercera at w
  omega

theorem noV (w : Tercera x) (a : Extremo t) (d : 2*t+1=x) : False := by
  have z := fuera a
  unfold Tercera at w
  omega

theorem noCuatro (w : Tercera x) (a : Extremo t) (d : I x i=(t,i+1)) : False := by
  have z := fuera a
  have ⟨b,g⟩ := limite w
  have p : 1<x := by
    by_cases e : x=1
    · rw [e] at d
      have y := congrArg Prod.snd d
      change i+A 1=i+1 at y
      rw [A,if_pos (by decide : 1≤1)] at y
      omega
    omega
  by_cases r : x%2=0
  · obtain ⟨y,k,o,u⟩ := TerceraEntrante.par r w i
    rw [u] at d
    have := (justo k (by omega) d).1
    omega
  by_cases f : x%4=1
  · rw [idoble (b:=(3*x+1)/4) p b f (by omega)] at d
    have := (justo (by omega) (by omega) d).1
    exact noD w a (by omega)
  have y := (opciones p b d (by omega)).resolve_left f
  rw [im p b f y] at d
  have m : 1<x/2 := by
    unfold Tercera at w
    omega
  have := (justo m (by omega) d).1
  exact noV w a (by omega)

theorem exclusion (a : Extremo t) (h : I (18*n+13) i=(t,j)) : i+4<j := by
  by_cases k : j≤i+2
  · exact False.elim (corto (lista h k).1 a)
  obtain ⟨x,u,e⟩ := primera h (by omega)
  obtain ⟨y,v,f⟩ := segunda e (by omega) u
  obtain ⟨z,w,l⟩ := tercera f (by omega) v
  rcases (show j=i+3 ∨ j=i+4 ∨ i+4<j by omega) with rfl|rfl|q
  · exact False.elim (noTres w a l)
  · exact False.elim (noCuatro w a l)
  exact q

def Entrada (t k : Nat) := ∃ s, 1<s ∧ Terminal s ∧ Paso libre (s,0) (t,k)

theorem minimo (a : Extremo t) {k : Nat} (b : Entrada t k) : 6≤k := by
  obtain ⟨s,g,p,u⟩ := b
  obtain ⟨n,f⟩ := corresponde (by omega) p (by omega)
  have h := ListaTerminales.unico (Paso.real (U:=libre) 0 trivial f) u
  have := exclusion a h
  omega

theorem exacto (a : Extremo t) (p : Terminal t) : Entrada t 6 := by
  have := fuera a
  obtain ⟨s,k,g,b,h,u⟩ := SeisEntrante.universal (by omega) p 0
  have e := minimo a (k:=k) ⟨s,g,b,u⟩
  exact ⟨s,g,b,by rwa [show 6=k by omega]⟩

theorem testigo : Entrada 871 6 ∧ ∀ k, Entrada 871 k → 6≤k := by
  have a : Extremo 871 := Or.inr (by decide)
  refine ⟨exacto a ?_,fun _ => minimo a⟩
  exact (clase (by decide)).mpr (Or.inr ⟨by decide,2943,⟨3,109,by decide,by decide,by decide⟩,by decide⟩)

end OptimoEntrante
#print axioms OptimoEntrante.exclusion
#print axioms OptimoEntrante.minimo
#print axioms OptimoEntrante.exacto
#print axioms OptimoEntrante.testigo
