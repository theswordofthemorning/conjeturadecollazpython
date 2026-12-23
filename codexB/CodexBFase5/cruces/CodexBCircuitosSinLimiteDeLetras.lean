import CodexBErrorDeOchoUnidades
import CodexBAnchoDeLaLectura

/- Codex B · R228. Si el viaje por los sitios es inyectivo, en
   cada resolución hay una vuelta simple expansiva en la parte
   recurrente del grafo. Los enlaces pueden estar intercalados. -/
namespace CodexBCircuitosSinLimiteDeLetras
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo impares)
open CodexBPalabrasDeCincoLetras (Dibujo)
open CodexBCincoPorCuatro (cantidad)
open CodexBMinimosPorDibujo (Menor Simple pasa mantiene vuelta paso cambia)
open CodexBCircuitoDeMinimos (suma Crece)
open CodexBCircuitoQueInsiste (Circuito Frecuente Cola fija cerrada)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x w N b d m : ℕ}
set_option maxHeartbeats 1450000

def Escapa (w : ℕ) := Function.Injective (fun i=>U^[i] w)

theorem sale (h : Escapa w) (M : ℕ) : ∃ N, ∀ i, N ≤ i → M≤U^[i] w := by
  have u := Function.Injective.tendsto_cofinite h
  rw [Nat.cofinite_eq_atTop] at u
  exact Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp u M)

theorem por_encima (p : Sitio w) (h : Escapa w) (b M : ℕ) :
    ∃ N x d, let f := pasa (Cola w N) b
             Menor (Cola w N) b x ∧ 0<d ∧ d≤cantidad b ∧ f^[d] x=x ∧
             Simple b x d f ∧ Crece f x d ∧
             (∀ i, let y := f^[i] x
                   M≤y ∧ Sitio y ∧ Dibujo (U y) (f y) b ∧ Frecuente w y (b+1)) ∧
             ∃ i<d, let y := f^[i] x
                    f y+9*2^CodexBPalabrasDeCincoLetras.tiempo (U y) b ≤ U y := by
  obtain ⟨n,t⟩ := fija p (b+1)
  obtain ⟨m,u⟩ := sale h (16^cantidad b+1+M)
  let N := max n m
  have c := cerrada p N
  have a : (Cola w N).Nonempty := ⟨_,N,le_rfl,rfl⟩
  have l : ∀ y∈Cola w N, 16^cantidad b+1+M≤y := by
    rintro _ ⟨i,r,rfl⟩
    exact u i ((le_max_right ..).trans r)
  obtain ⟨x,d,r,v,k,e,s⟩ := vuelta c a b
  refine ⟨N,x,d,r,v,k,e,s,?_,?_,?_⟩
  · apply CodexBErrorDeOchoUnidades.circuito _ v _ e
    · intro i
      have z := (mantiene c r i).1
      exact ⟨c.sitios z,(paso c z b).2.2⟩
    exact (Nat.pow_le_pow_right (by decide : 0<16) k).trans_lt (by have := l _ r.1;omega)
  · intro i
    have q := (mantiene c r i).1
    refine ⟨(Nat.le_add_left ..).trans (l _ q),c.sitios q,(paso c q b).2.1,t _ ?_⟩
    obtain ⟨j,k,g⟩ := q
    exact ⟨j,(le_max_left ..).trans k,g⟩
  by_contra y
  have j : ∀ i<d, pasa (Cola w N) b ((pasa (Cola w N) b)^[i] x)=U ((pasa (Cola w N) b)^[i] x) := by
    intro i i₀
    by_contra t₀
    exact y ⟨i,i₀,cambia c (mantiene c r i).1 t₀⟩
  rw [CodexBCircuitoDeMinimos.real j] at e
  obtain ⟨i,_,g⟩ := r.1
  rw [←g,←Function.iterate_add_apply] at e
  have u₀ : d+i = i := h e
  omega

theorem todos (p : Sitio w) (h : Escapa w) (b : ℕ) : Circuito w b := by
  obtain ⟨N,x,d,_,v,k,e,s,g,t,_⟩ := por_encima p h b 0
  exact ⟨_,_,_,v,k,e,s,g,fun i=>(t i).2⟩

end CodexBCircuitosSinLimiteDeLetras
#print axioms CodexBCircuitosSinLimiteDeLetras.sale
#print axioms CodexBCircuitosSinLimiteDeLetras.por_encima
#print axioms CodexBCircuitosSinLimiteDeLetras.todos

