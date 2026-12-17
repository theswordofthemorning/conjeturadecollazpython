/- Una flecha real de coste uno aterriza directamente en el terminal.
   Es estrictamente creciente y tiene inversa única en su imagen. -/
import PeriodoTerminal
import HojasFuente
namespace FlechaUnitaria
open Salidas Copa VecinasPrefijo TerminalesHuella FuenteTerminal PesoFlechas ListaTerminales

def Unidad (s t : Nat) := ∃ n, Fuente n s ∧ t=18*n+13 ∧ Terminal t

variable {s t n i j x : Nat}

theorem coste (n : Nat) : A (18*n+13)=0 ↔ Terminal (18*n+13) := by
  constructor
  · intro q b w
    rw [A,if_neg (by omega : ¬18*n+13≤1),if_neg (by omega : ¬(18*n+13)%3=2)] at q
    split at q
    · omega
    split at q
    · omega
    rename_i g h
    apply h
    rw [show (18*n+13)/2=b by unfold Baja at w; omega]
    exact w
  intro u
  have y := (fin (by omega) u 0).1
  simp only [I,Prod.mk.injEq,Nat.zero_add] at y
  exact y.2

theorem paso (g : 1<s) (h : Terminal s) :
    Paso libre (s,i) (t,i+1) ↔ Unidad s t := by
  constructor
  · intro e
    obtain ⟨m,f⟩ := corresponde (by omega) h (by omega)
    have v := ListaTerminales.unico e (Paso.real (U:=libre) i trivial f)
    have a := congrArg Prod.snd v
    change i+1=i+1+A (18*m+13) at a
    have z := (coste m).mp (by omega)
    rw [(fin (by omega) z _).1] at v
    have := congrArg Prod.fst v
    exact ⟨m,f,by exact this,by rwa [show t=18*m+13 from this]⟩
  rintro ⟨m,f,rfl,z⟩
  have v := Paso.real (U:=libre) i trivial f
  rwa [(fin (by omega) z _).1] at v

theorem crece (u : Unidad s t) : 1<s ∧ 9*s+5≤8*t := by
  obtain ⟨n,f,rfl,_⟩ := u
  have := (valor f).2
  have := RelojFuente.limite (by omega) f.1
  omega

theorem anterior (u : Unidad s t) (v : Unidad x t) : s=x := by
  obtain ⟨n,f,a,_⟩ := u
  obtain ⟨m,g,b,_⟩ := v
  rw [show m=n by omega] at g
  exact unica f g

theorem siguiente (u : Unidad s t) (v : Unidad s x) : t=x := by
  obtain ⟨n,f,a,_⟩ := u
  obtain ⟨m,g,b,_⟩ := v
  have := indice f g
  omega

theorem imagen (h : Terminal t) : (∃ s, Unidad s t) ↔ t%18=13 := by
  constructor
  · rintro ⟨s,n,_,e,_⟩
    omega
  intro y
  obtain ⟨s,b⟩ := hay (show 0<16*(t/18)+11 by omega)
  exact ⟨s,t/18,b,by omega,h⟩

theorem llega (u : Unidad s t) : Llega s ↔ Llega t := by
  obtain ⟨n,f,rfl,_⟩ := u
  obtain ⟨r,v,h,o,a⟩ := (valor f).1
  have e := Triangulo.racha _ _ _ h
  have y : iterar (r+1) s=18*n+13 := by
    rw [sumar]
    change T _=_
    unfold T
    split <;> omega
  exact mismo_fin ⟨r+1,0,y⟩

theorem bases : (∀ x, 0<x → Llega x) ↔
    ∀ s, 1<s → Terminal s → s%18≠13 → Llega s := by
  refine ⟨fun a s g _ _ => a s (by omega),?_⟩
  intro b
  have y (t : Nat) (g : 0<t) (h : Terminal t) : Llega t := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases z : t=1
      · subst t; exact ⟨0,rfl⟩
      by_cases k : t%18=13
      · obtain ⟨s,u⟩ := (imagen h).mpr k
        have q := crece u
        apply (llega u).mp
        obtain ⟨n,f,_⟩ := u
        exact ih _ (by omega) (by omega) f.2
      exact b t (by omega) h k
  intro x g
  obtain ⟨t,⟨j,r⟩,h⟩ := hay g
  exact (fin_comun r).mpr (y t (VecinasPrefijo.cota g r).1 h)

end FlechaUnitaria
#print axioms FlechaUnitaria.coste
#print axioms FlechaUnitaria.paso
#print axioms FlechaUnitaria.crece
#print axioms FlechaUnitaria.anterior
#print axioms FlechaUnitaria.siguiente
#print axioms FlechaUnitaria.imagen
#print axioms FlechaUnitaria.llega
#print axioms FlechaUnitaria.bases
