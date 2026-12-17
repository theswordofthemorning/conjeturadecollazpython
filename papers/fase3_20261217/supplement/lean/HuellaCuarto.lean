/- Ninguna de las entradas hasta j=24 deja sin apoyo el lado derecho
   de una pareja pendiente al plazo de su franja. -/
import BordeCuarto
import PlazoVecinas
namespace HuellaCuarto
open Salidas RachaDerecha DosTrasRacha CuartoRacha MetasCuarto BordeCuarto
open ArbolSalida TablaCuarto HuellaPrefijo InduccionVecinas InduccionTresClases

def r1 : Nodo := ⟨382205952,101187584,6377292,7534412⟩
def r2 : Nodo := ⟨764411904,202375168,19131876,21446116⟩

set_option maxRecDepth 4096 in
theorem dos : buscar 1 0 0 19 (raiz 2 1 2 2)=[(18,r1),(19,r2)] := by decide +kernel

set_option maxHeartbeats 550000 in
theorem sesenta {k F j : Nat} (g : 0<k) (e : Rama k 2 F)
    (b : Escala F F) (y : F%16=9) (p : Entrada k (9*k+2) 2 j) (u : j≤24) : False := by
  have a := p.1
  have l := necesarias e b p
  obtain ⟨v,h,_,rfl⟩ := e
  rcases l with t|⟨_,⟨d,rfl,r⟩|⟨d,rfl,r|⟨w,r⟩⟩⟩|t
  · exact absurd t.1 (by omega)
  · have z : iterar d (9*k+2)=3*(1*(3^2*v))+5 := by rw [Nat.one_mul,r]
    have := UmbralCuarto.acotar g a h z (TablaCuarto.tres 2 (by decide) 1 (by decide))
    exact (Nat.not_lt_of_ge (show d≤2+18 by omega)) this
  · have z : Sitio (1*k+0) (9*k+2) := by simpa using a
    obtain ⟨n,m,q⟩ := cubre (by omega) z 19 0 d (raiz 2 1 2 2)
      (by decide) (by omega) (by unfold Vale raiz; dsimp; rw [r]; grind)
    rw [dos] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    rcases m with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp only [Vale,r1,r2] at q <;> grind
  · grind
  exact absurd t.1 (by omega)

set_option maxHeartbeats 550000 in
theorem apoyo {k s F H j A : Nat} (g : 0<k) (t : plazo k≤H)
    (e : Rama k s F) (p : Entrada k A s j) (u : j≤24)
    (n : ¬Completa k H) : Apoyada k H (81*k+20) := by
  have h : 24≤H := by
    unfold plazo altura at t
    have := Nat.le_max_left 20 k.log2
    omega
  obtain ⟨G,b,_,_⟩ := valor e
  obtain ⟨y,c⟩ := seis g e b p u (fun z => n (PlazoVecinas.cuatro z (by omega)))
  unfold Residuo at c
  have m : s+4≤H := by omega
  have r := directos (H:=H) (x:=A) (y:=81*k+20) ⟨j,s+4,by omega,m,p.2.1⟩
  have l := directos (H:=H) (x:=81*k+20) (y:=A) ⟨s+4,j,m,by omega,p.2.1.symm⟩
  rcases p.1 with ⟨i,d,rfl⟩|⟨i,d,rfl⟩
  · by_cases w : i<k
    · exact ⟨i,_,w,Or.inl rfl,l⟩
    rw [show i=k by omega] at r p
    have x : ¬Apoyada k H (9*k+2) := fun v => n (Or.inr ⟨r,Or.inl v⟩)
    have z := (filtrar g (by omega) t (fun f => x (incluye (.inl rfl) (.inl f)))).1
    unfold TresClasesIzquierda.Tres at z
    have q : s=2 := by omega
    subst s
    have eq : G=F := by obtain ⟨v,hv,_,a⟩ := e; grind
    rw [eq] at b y
    exact False.elim (sesenta g e b y p u)
  exact ⟨i,_,d,Or.inr rfl,l⟩

#print axioms dos
#print axioms sesenta
#print axioms apoyo
end HuellaCuarto
