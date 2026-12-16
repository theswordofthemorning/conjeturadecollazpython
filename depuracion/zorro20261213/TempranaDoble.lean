/- Un visitante de reloj hasta 400 en el prefijo sólo puede dejar un
   lado sin apoyo pendiente si llega desde la fecha 14 de ese lado. -/
import TreceDoble
import HuellaCuarto
namespace TempranaDoble
open Salidas TresUnos InduccionVecinas InduccionTresClases HuellaPrefijo
open SincroniaDoble RachaDerecha DosTrasRacha CuartoRacha

theorem tarde {k H i j : Nat} (g : 1048576≤k) (t : plazo k≤H)
    (n : Doble k H) (li : i≤H) (lj : j≤H) (ui : i≤400) (uj : j≤400)
    (e : iterar i (9*k+2)=iterar j (81*k+20)) : i=j ∧ 14≤i := by
  have w := (sincronia g n li lj ui uj e).1
  subst j
  refine ⟨rfl,Nat.le_of_not_lt ?_⟩
  intro b
  apply TreceDoble.criba g t n
  unfold TreceDoble.Iguales
  rw [show 13=i+(13-i) by omega,sumar,sumar,e]

theorem derecha {k H i j A : Nat} (g : 1048576≤k) (t : plazo k≤H)
    (n : ¬Completa k H) (x : Sitio k A) (li : i≤13) (lj : j≤H) (uj : j≤400)
    (e : iterar j A=iterar i (81*k+20)) : Apoyada k H (81*k+20) := by
  have h : 24≤H := by
    unfold plazo altura at t
    have := Nat.le_max_left 20 k.log2
    omega
  have a := directos (H:=H) (x:=81*k+20) (y:=A) ⟨i,j,by omega,lj,e.symm⟩
  rcases x with ⟨m,l,rfl⟩|⟨m,l,rfl⟩
  · by_cases w : m<k
    · exact ⟨m,_,w,Or.inl rfl,a⟩
    rw [show m=k by omega] at e
    have r := directos (H:=H) (x:=9*k+2) (y:=81*k+20) ⟨j,i,lj,by omega,e⟩
    have d : Doble k H := ⟨fun u => n (Or.inr ⟨r,Or.inl u⟩),
      fun u => n (Or.inr ⟨r,Or.inr u⟩)⟩
    have := tarde g t d lj (by omega) uj (by omega) e
    omega
  exact ⟨m,_,l,Or.inr rfl,a⟩

theorem izquierda {k H i j A : Nat} (g : 1048576≤k) (t : plazo k≤H)
    (n : ¬Completa k H) (x : RaicesGrafo.Lado k A ∨
      ∃ l, l<k ∧ RaicesGrafo.Lado l A) (o : A≠9*k+2)
    (li : i≤13) (lj : j≤H) (uj : j≤400)
    (e : iterar j A=iterar i (9*k+2)) : Apoyada k H (9*k+2) := by
  have h : 24≤H := by
    unfold plazo altura at t
    have := Nat.le_max_left 20 k.log2
    omega
  have a := directos (H:=H) (x:=9*k+2) (y:=A) ⟨i,j,by omega,lj,e.symm⟩
  rcases x with (r|rfl)|⟨m,l,z⟩
  · exact absurd r o
  · have d : Doble k H := ⟨fun u => n (Or.inr ⟨a,Or.inl u⟩),
      fun u => n (Or.inr ⟨a,Or.inr u⟩)⟩
    have := tarde g t d (by omega) lj (by omega) uj e.symm
    omega
  exact ⟨m,_,l,z,a⟩

theorem corta {k H s F : Nat} (g : 1048576≤k) (t : plazo k≤H)
    (x : ¬Apoyada k H (9*k+2)) (e : Rama k s F) : s≤2 := by
  have r : (81*k+21)%8≠0 := by
    by_cases w : k=39768215
    · subst k; decide
    have z := (filtrar (by omega) w t (fun a => x (incluye (.inl rfl) (.inl a)))).1
    unfold TresClasesIzquierda.Tres at z
    omega
  obtain ⟨v,h,_,_⟩ := e
  apply Nat.le_of_not_lt
  intro u
  apply r
  rw [h]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd
    (Nat.pow_dvd_pow 2 (show 3≤s by omega)) v)

theorem cuarto {k s F H j A : Nat} (g : 1048576≤k) (t : plazo k≤H)
    (e : Rama k s F) (p : Entrada k A s j) (lj : j≤H) (u : j≤400)
    (n : ¬Completa k H) : Apoyada k H (81*k+20) := by
  obtain ⟨G,b,_,_⟩ := valor e
  obtain ⟨q,r,w⟩ : ∃ q, (q=1 ∨ q=3) ∧ G=q*F := by
    rcases b with ⟨_,a⟩|⟨_,a⟩
    · exact ⟨1,Or.inl rfl,by omega⟩
    exact ⟨3,Or.inr rfl,a⟩
  have v := (UmbralCuarto.casos (by omega) e r w b p).1
  have h := (BordeCuarto.limites (by omega) e b p).1
  have m : s+4≤H := by omega
  rcases p.1 with ⟨l,o,z⟩|⟨l,o,z⟩
  · by_cases y : l<k
    · exact ⟨l,A,y,Or.inl z,directos ⟨s+4,j,m,lj,p.2.1.symm⟩⟩
    have f : A=9*k+2 := by omega
    have a := p.2.1
    rw [f] at a
    have cr := directos (H:=H) (x:=9*k+2) (y:=81*k+20) ⟨j,s+4,lj,m,a⟩
    have x : ¬Apoyada k H (9*k+2) := fun l => n (Or.inr ⟨cr,Or.inl l⟩)
    have := corta g t x e
    exact derecha g t n p.1 (by omega) lj u p.2.1
  exact ⟨l,A,o,Or.inr z,directos ⟨s+4,j,m,lj,p.2.1.symm⟩⟩

#print axioms tarde
#print axioms derecha
#print axioms izquierda
#print axioms corta
#print axioms cuarto
end TempranaDoble
